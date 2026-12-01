#!/usr/bin/env python3
"""Three reproducible rounds of dihedral MRA moment searches (NumPy/SciPy)."""
import argparse
import itertools
import json
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from scipy.optimize import minimize


def action_table(L):
    j = np.arange(L)
    return np.array([(sign * j + offset) % L for sign in (1, -1) for offset in range(L)])


class MomentMap:
    """One coordinate per unordered D_L orbit, weighted by its full tensor multiplicity."""
    def __init__(self, L, K):
        self.L, self.K = L, K
        self.group = action_table(L)
        self.fourier = np.exp(-2j * np.pi * np.outer(np.arange(L), np.arange(L)) / L)
        self.perms = np.array(list(itertools.permutations(range(K))))
        self.blocks = []
        self.representatives = []
        for degree in (1, 2, 3):
            seen = set()
            reps, multiplicity = [], []
            for indices in itertools.combinations_with_replacement(range(L), degree):
                if indices in seen:
                    continue
                orbit = {tuple(sorted(row)) for row in self.group[:, indices]}
                seen.update(orbit)
                reps.append(indices)
                multiplicity.append(sum(len(set(itertools.permutations(t))) for t in orbit))
            indices = self.group[:, np.asarray(reps)].transpose(1, 0, 2).copy()
            self.representatives.append((np.asarray(reps), np.sqrt(multiplicity)))
            n = len(reps)
            bins = indices + (np.arange(n) * L)[:, None, None]
            self.blocks.append((indices, bins, np.sqrt(multiplicity), n))

    def features(self, x):
        values, jacobians = [], []
        for idx, bins, scales, n in self.blocks:
            z = x[idx]
            degree = z.shape[-1]
            values.append(z.prod(axis=-1).mean(axis=1) * scales)
            jac = np.zeros(n * self.L)
            for col in range(degree):
                if degree == 1:
                    deriv = None
                elif degree == 2:
                    deriv = z[:, :, 1-col].ravel()
                else:
                    deriv = (z[:, :, (col+1) % 3] * z[:, :, (col+2) % 3]).ravel()
                jac += np.bincount(bins[:, :, col].ravel(), weights=deriv, minlength=n*self.L)
            jacobians.append(jac.reshape(n, self.L) * (scales / len(self.group))[:, None])
        return np.concatenate(values), np.vstack(jacobians)

    def orbit(self, x, y):
        k = np.arange(self.K)
        diffs = x[:, None, None, :] - y[None, :, self.group]
        cost = (diffs**2).sum(axis=-1)
        best_g = cost.argmin(axis=-1)
        pair_cost = cost.min(axis=-1)
        totals = pair_cost[k, self.perms].sum(axis=1)
        pi = self.perms[totals.argmin()]
        distance = np.sqrt(totals.min() / self.K)
        gx, gy = np.zeros_like(x), np.zeros_like(y)
        if distance > 0:
            for i, j in enumerate(pi):
                g = best_g[i, j]
                gx[i] = diffs[i, j, g] / (self.K * distance)
                gy[j, self.group[g]] = -gx[i]
        return distance, np.r_[gx.ravel(), gy.ravel()], np.sqrt(pair_cost.min())

    def barrier(self, x):
        fourier = x @ self.fourier.T
        power = np.maximum(abs(fourier)**2, 1e-30)
        grad = -2 * np.real((fourier.conj() / power**2) @ self.fourier)
        return (1/power).sum(), grad.ravel()


def dyadic_integers(data):
    """A common binary denominator makes the complete orbit sum exact for stored floats."""
    data = np.asarray(data)
    ratios = [float(v).as_integer_ratio() for v in data.flat]
    denominator = max(d for _, d in ratios)
    integers = np.array([n*(denominator//d) for n, d in ratios], dtype=object)
    return integers.reshape(data.shape), denominator


def exact_orbit_differences(x, wx, y, wy, representatives=None):
    # No subtractive roundoff: convert the signed dyadic sum to float only once.
    L = x.shape[1]
    group = action_table(L)
    signals, denominator = dyadic_integers(np.concatenate([x, y]))
    weights, weight_den = dyadic_integers(np.r_[wx, -wy])
    images = signals[:, group].reshape(-1, L)
    weights = np.repeat(weights, len(group))
    differences = []
    for degree in (1, 2, 3):
        if representatives is None:
            tensor = images
            for axis in range(1, degree):
                tensor = tensor[..., None] * images.reshape((-1,) + (1,)*axis + (L,))
            matrix = tensor.reshape(len(images), -1)
        else:
            indices, _ = representatives[degree-1]
            matrix = images[:, indices].prod(axis=2)
        numerator = weights @ matrix
        divisor = weight_den * len(group) * denominator**degree
        values = np.asarray(numerator / divisor, dtype=float)
        if representatives is not None:
            values *= representatives[degree-1][1]
        differences.append(values)
    return differences


def direct_residual(x, wx, y, wy):
    """Independently form every ordered tensor coordinate by integer arithmetic."""
    vectors = exact_orbit_differences(x, wx, y, wy)
    norms = [float(np.linalg.norm(v)) for v in vectors]
    return float(np.linalg.norm(norms)), norms


def refine_sector(model, v):
    """Use true dyadic residuals to refine coefficients in a near-flat two-variable basin."""
    def vector(point):
        return np.concatenate(exact_orbit_differences(*model.decode(point), model.m.representatives))
    for _ in range(3):
        residual = vector(v)
        _, jac = model.residual(v)
        proposal = v + np.linalg.lstsq(jac, -residual, rcond=1e-10)[0]
        if np.linalg.norm(vector(proposal)) >= np.linalg.norm(residual):
            break
        v = proposal
    # Two adjacent sums a +/- u may round differently. Probe the local floating grid.
    # Steps span the ULP at the common background, where reconstructed entries are stored.
    offsets = np.arange(-3, 4)*np.spacing(2.)
    candidates = [v + [i, j] for i in offsets for j in offsets]
    return min(candidates, key=lambda c: np.linalg.norm(vector(c)))


def probabilities(logits):
    z = np.r_[logits, 0.]
    z = np.exp(z-z.max())
    return z / z.sum()


class OpenModel:
    def __init__(self, moment_map, rng, anchored):
        self.m = moment_map
        self.fixed_mixture = None
        self.anchored = anchored
        L, K = self.m.L, self.m.K
        self.fixed = np.r_[rng.uniform(-.8, .8, K*L), rng.uniform(-.5, .5, K-1)]
        self.initial = np.r_[rng.uniform(-.8, .8, K*L), rng.uniform(-.5, .5, K-1)]
        if not anchored:
            self.initial = np.r_[self.fixed, self.initial]

    def decode(self, v):
        m = self.m
        split = m.K*m.L
        left, right = (self.fixed, v) if self.anchored else np.split(v, 2)
        return (left[:split].reshape(m.K, m.L), probabilities(left[split:]),
                right[:split].reshape(m.K, m.L), probabilities(right[split:]))

    def mixture(self, x, w):
        features, jacs = zip(*(self.m.features(row) for row in x))
        features = np.array(features)
        value = w @ features
        jac_logits = ((features - value)*w[:, None])[:-1].T
        return value, np.column_stack([*[wi*j for wi, j in zip(w, jacs)], jac_logits])

    def residual(self, v):
        x, wx, y, wy = self.decode(v)
        a, ja = self.fixed_mixture if self.anchored else self.mixture(x, wx)
        b, jb = self.mixture(y, wy)
        return a-b, -jb if self.anchored else np.column_stack([ja, -jb])

    def regularizer_gradient(self, grad):
        gx, gy = np.split(grad, 2)
        zeros = np.zeros(self.m.K-1)
        return np.r_[gy, zeros] if self.anchored else np.r_[gx, zeros, gy, zeros]


class SectorModel:
    """Search two unrestricted coefficients on a symmetry-adapted slice."""
    def __init__(self, moment_map, rng):
        self.m = moment_map
        L = self.m.L
        self.a = np.full(L, 2.)
        self.a[0] += 4.
        self.b = np.zeros(L)
        self.b[[1, L-1]] = [1., -1.]
        self.c = np.zeros(L)
        if L == 4:
            self.c = 2*self.b
        else:
            self.c[[2, L-2]] = [1., -1.]
        self.initial = rng.uniform(-1.7, 1.7, 2)
        self.x = np.array([self.a+self.b, self.a+self.c])
        self.w = np.full(self.m.K, 1/self.m.K)
        self.dy = np.array([[self.b, self.c], [self.c, -self.b]])
        if self.m.K == 3:
            self.x = np.vstack((self.x, self.a))
            self.dy = np.concatenate([self.dy, np.zeros((1, 2, L))], axis=0)
        self.base = sum(w*self.m.features(row)[0] for w, row in zip(self.w, self.x))

    def decode(self, v):
        y = self.a + np.einsum("kpl,p->kl", self.dy, v)
        return self.x, self.w, y, self.w

    def residual(self, v):
        _, _, y, _ = self.decode(v)
        f, j = zip(*(self.m.features(row) for row in y))
        return self.base - self.w @ np.array(f), -np.einsum("k,kfl,kpl->fp", self.w, j, self.dy)

    def regularizer_gradient(self, grad):
        gy = np.split(grad, 2)[1].reshape(self.m.K, self.m.L)
        return np.einsum("kl,kpl->p", gy, self.dy)


def polish(model, v):
    """Take minimum-norm Newton corrections in the original moment coordinates."""
    best_norm = np.inf
    for iteration in range(24):
        residual, jac = model.residual(v)
        norm = np.linalg.norm(residual)
        if norm >= best_norm or norm < 2e-16:
            break
        best_norm = norm
        step = np.linalg.lstsq(jac, -residual, rcond=1e-10)[0]
        for damping in (1., .5, .25, .125):
            proposal = v + damping*step
            if np.linalg.norm(model.residual(proposal)[0]) < norm:
                v = proposal
                break
        else:
            break
    return v


def run_trial(task):
    round_id, L, K, seed, maxiter = task
    rng = np.random.default_rng(np.random.SeedSequence([seed, L, K, round_id]))
    m = MomentMap(L, K)
    model = SectorModel(m, rng) if round_id == 3 else OpenModel(m, rng, anchored=round_id == 1)
    if round_id == 1:
        x, wx, _, _ = model.decode(model.initial)
        model.fixed_mixture = model.mixture(x, wx)

    def objective(v):
        residual, jac = model.residual(v)
        x, _, y, _ = model.decode(v)
        dist, gd, _ = m.orbit(x, y)
        penalty, gp = m.barrier(np.vstack([x, y]))
        gap = max(0., .30-dist)
        loss = residual @ residual + 8*gap**2 + 1e-9*penalty
        reg_grad = 1e-9*gp - 16*gap*gd
        return loss, 2 * jac.T @ residual + model.regularizer_gradient(reg_grad)

    init = model.initial
    limits = ([(-3, 3)] * len(init))
    result = minimize(objective, init, jac=True, method="L-BFGS-B", bounds=limits,
                      options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-11, "maxls": 45})
    v = polish(model, result.x)
    if round_id == 3:
        v = refine_sector(model, v)
    x, wx, y, wy = model.decode(v)
    residual, degrees = direct_residual(x, wx, y, wy)
    sep, _, pair_min = m.orbit(x, y)
    min_freq = float(abs(np.fft.fft(np.vstack([x, y]))).min())
    summary = {"round": round_id, "L": L, "K": K, "seed": seed, "iterations": int(result.nit),
               "optimizer_status": int(result.status), "residual": residual,
               "orbit_RMS": float(sep), "min_cross_orbit": float(pair_min), "min_DFT_abs": min_freq}
    if residual < 1e-14 and sep > .1 and min_freq > 1e-8:
        hit = dict(summary, X=x.tolist(), Y=y.tolist(), w=wx.tolist(), w_prime=wy.tolist(),
                   per_degree_norm=degrees)
        if round_id == 3:
            hit.update(p=float(v[0]), q=float(v[1]), initial_pq=init.tolist())
        return summary, hit
    return summary, None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rounds", nargs="+", type=int, choices=(1, 2, 3), default=[1, 2, 3])
    p.add_argument("--seeds", nargs="+", type=int, default=[17, 43, 89])
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--maxiter", type=int, default=200)
    p.add_argument("--output", type=Path, default=Path(__file__).resolve().with_name("numerical_hits.json"))
    args = p.parse_args()
    tasks = list(itertools.product(args.rounds, range(4, 9), [2, 3], args.seeds, [args.maxiter]))
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        pairs = list(pool.map(run_trial, tasks))
    result = {
        "rounds": args.rounds, "seeds": args.seeds, "maxiter": args.maxiter,
        "residual_definition": "sqrt(sum_d ||M_X^d-M_Y^d||_F^2), direct ordered orbit tensors",
        "checker": "exact integer summation of dyadic inputs and weights; one float conversion per tensor entry",
        "delta": .30, "lambda_separation": 8, "lambda_DFT": 1e-9,
        "trials": [s for s, _ in pairs], "hits": [hit for _, hit in pairs if hit is not None]}
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    for r in args.rounds:
        print(f"round {r}: {sum(h['round']==r for h in result['hits'])}/{sum(t[0]==r for t in tasks)} hits", flush=True)


if __name__ == "__main__":
    main()
