"""Exact SymPy verification of 3D low-resolution SO(3)/O(3) moment ranks."""

from collections import defaultdict
import random
import sympy as sp


def molien_so3_o3(ells, max_d=6):
    """Return exact Hilbert series dimensions deg 1..max_d for SO(3) and O(3)."""
    def run(with_inversion=False):
        poly = [defaultdict(int) for _ in range(max_d + 1)]
        poly[0][0] = 1
        for l in ells:
            sgn = (-1) ** l if with_inversion else 1
            for m in range(-l, l + 1):
                for d in range(1, max_d + 1):
                    for k, val in list(poly[d - 1].items()):
                        poly[d][k + m] += sgn * val
        return [(2 * poly[d][0] - poly[d][1] - poly[d][-1]) // 2 for d in range(1, max_d + 1)]

    so3 = run(False)
    inv = run(True)
    o3 = [(a + b) // 2 for a, b in zip(so3, inv)]
    return so3, o3


def single_invariants(s, u, Q):
    """Return the six fundamental invariants (s, P1, P2, C1, C2, D4) on V_0 + V_1 + V_2."""
    p1 = sum(x * x for x in u)
    q2 = [[sum(Q[i][k] * Q[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    p2 = sum(q2[i][i] for i in range(3))
    qu = [sum(Q[i][j] * u[j] for j in range(3)) for i in range(3)]
    c1 = sum(u[i] * qu[i] for i in range(3))
    c2 = sum(q2[i][k] * Q[k][i] for i in range(3) for k in range(3))
    d4 = sum(qu[i] * qu[i] for i in range(3))
    return [s, p1, p2, c1, c2, d4]


def main():
    # 1. Exact Molien series dimensions
    so3_2, o3_2 = molien_so3_o3([0, 1, 2], 6)
    assert so3_2 == [1, 3, 5, 9, 13, 23], so3_2
    assert o3_2 == [1, 3, 5, 9, 13, 22], o3_2
    assert sum(so3_2[:4]) == 18 and sum(o3_2[:4]) == 18

    so3_3, o3_3 = molien_so3_o3([0, 1, 2, 3], 4)
    assert so3_3 == [1, 4, 8, 26], so3_3
    assert o3_3 == [1, 4, 8, 23], o3_3
    assert sum(so3_3) == 39 and sum(o3_3) == 36

    so3_2r, o3_2r = molien_so3_o3([0, 0, 1, 1, 2, 2], 4)
    assert so3_2r == [2, 9, 28, 87], so3_2r
    assert o3_2r == [2, 9, 26, 75], o3_2r
    assert sum(so3_2r) == 126 and sum(o3_2r) == 112

    # 2. Algebraic independence of the 6 fundamental invariants wrt 9 raw variables
    raw_syms = sp.symbols("s u0 u1 u2 q11 q22 q12 q13 q23")
    s0, u0, u1, u2, q11, q22, q12, q13, q23 = raw_syms
    q_mat = [[q11, q12, q13], [q12, q22, q23], [q13, q23, -(q11 + q22)]]
    inv6 = single_invariants(s0, [u0, u1, u2], q_mat)
    jac6 = sp.Matrix([[sp.diff(expr, var) for var in raw_syms] for expr in inv6])
    pt = {s0: 3, u0: 2, u1: 5, u2: 7, q11: 11, q22: 13, q12: 17, q13: 19, q23: 23}
    assert jac6.subs(pt).rank() == 6

    # Check the traceless 3x3 Cayley-Hamilton identity tr(Q^4) = 1/2 * tr(Q^2)^2
    qm = sp.Matrix(q_mat)
    assert sp.expand((qm**4).trace() - sp.Rational(1, 2) * ((qm**2).trace() ** 2)) == 0

    # 3. Exact rational Jacobian ranks of the 18 degree<=4 mixture invariants for K=1..6
    rng = random.Random(2026)
    for k in range(1, 7):
        syms = sp.symbols(f"s0:{k} p1_0:{k} p2_0:{k} c1_0:{k} c2_0:{k} d4_0:{k} w0:{k-1}")
        s_v, p1_v, p2_v, c1_v, c2_v, d4_v = [syms[a * k : (a + 1) * k] for a in range(6)]
        w_free = list(syms[6 * k :])
        w_v = w_free + [1 - sum(w_free)]
        moments = []
        for idx in range(18):
            expr = 0
            for i in range(k):
                s, p1, p2, c1, c2, d4 = s_v[i], p1_v[i], p2_v[i], c1_v[i], c2_v[i], d4_v[i]
                vals = [
                    s,
                    s**2, p1, p2,
                    s**3, s * p1, s * p2, c1, c2,
                    s**4, s**2 * p1, s**2 * p2, p1**2, p1 * p2, p2**2, s * c1, s * c2, d4,
                ]
                expr += w_v[i] * vals[idx]
            moments.append(expr)

        subs = {}
        for i in range(k):
            sv = rng.randrange(1, 50)
            uv = [rng.randrange(1, 50) for _ in range(3)]
            q11v, q22v, q12v, q13v, q23v = [rng.randrange(1, 50) for _ in range(5)]
            qm_i = [[q11v, q12v, q13v], [q12v, q22v, q23v], [q13v, q23v, -(q11v + q22v)]]
            iv = single_invariants(sv, uv, qm_i)
            for arr, val in zip([s_v, p1_v, p2_v, c1_v, c2_v, d4_v], iv):
                subs[arr[i]] = val
        for i in range(k - 1):
            subs[w_free[i]] = sp.Rational(i + 1, k * (k + 1) // 2)

        r_unk = sp.Matrix([[sp.diff(m, v).subs(subs) for v in syms] for m in moments]).rank()
        r_fix = sp.Matrix([[sp.diff(m, v).subs(subs) for v in syms[: 6 * k]] for m in moments]).rank()

        h = max(5 - k, 0)
        e_k = min(4, 2 * k - 1) - min(4, k)
        ind_k1 = 2 if k == 1 else 0
        pred_unk = 18 - h * (h + 1) // 2 - ind_k1
        pred_fix = pred_unk - e_k
        assert r_unk == pred_unk, f"K={k} unk: got {r_unk}, expected {pred_unk}"
        assert r_fix == pred_fix, f"K={k} fix: got {r_fix}, expected {pred_fix}"
        print(f"K={k}: r_unk={r_unk} (n={7*k-1}), r_fix={r_fix} (n={6*k}) verified.")

    print("All 3D SO(3)/O(3) low-resolution Molien counts and exact ranks verified.")


if __name__ == "__main__":
    main()
