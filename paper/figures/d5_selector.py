"""Regenerate the five-site figure, checking the moments of the plotted witness.

Run with Python 3, NumPy, SymPy and Matplotlib. The output is written alongside
this file. The Fourier convention is numpy.fft.fft (unnormalized forward DFT).
"""

from itertools import product
from pathlib import Path

import matplotlib
import numpy as np
import sympy as sp

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def group_moment(signal, degree):
    """Uniform dihedral moment computed in site coordinates."""
    reflection = signal[(-np.arange(5)) % 5]
    poses = np.stack([np.roll(view, shift) for view in (signal, reflection)
                      for shift in range(5)])
    indices = "ijkl"[:degree]
    contraction = ",".join("s" + j for j in indices) + "->" + indices
    return np.einsum(contraction, *([poses] * degree)) / len(poses)


def witness():
    a, b = (24 + 7 * sp.I) / 25, (12 + 5 * sp.I) / 13
    weights = np.array([1, 2, 4]) / 7
    positive_modes, selectors = [], []
    for root in (b, sp.conjugate(b)):
        z1 = sp.expand_complex(a**2 * root)
        z2 = sp.expand_complex(sp.conjugate(a) * root**2)
        assert sp.expand_complex(z1**2 * sp.conjugate(z2) - a**5) == 0
        assert sp.expand_complex(z1 * z2**2 - root**5) == 0
        selectors.append(sp.re(sp.expand_complex(z1**3 * z2)))
        positive_modes.append((complex(z1), complex(z2)))
    delta1 = (selectors[1] - selectors[0]) / 7
    assert delta1 > 0

    signals = np.empty((3, 2, 5))
    fourth = np.empty((3, 2, 5, 5, 5, 5))
    for label, dc in enumerate((10, 11, 12)):
        for branch, (z1, z2) in enumerate(positive_modes):
            spectrum = [dc, z1, z2, z2.conjugate(), z1.conjugate()]
            x = np.fft.ifft(spectrum)
            np.testing.assert_allclose(x.imag, 0, atol=1e-14)
            signals[label, branch] = x.real
            assert np.min(x.real) > 0
            np.testing.assert_allclose(np.fft.fft(x.real), spectrum)
            fourth[label, branch] = group_moment(x.real, 4)
        for degree in (1, 2, 3):
            np.testing.assert_allclose(group_moment(signals[label, 0], degree),
                                       group_moment(signals[label, 1], degree),
                                       rtol=1e-13, atol=1e-13)

    # Contract each actual fourth mixture tensor in Fourier coordinates.
    candidates = sorted(product((0, 1), repeat=3),
                        key=lambda bits: sum(bit << i for i, bit in enumerate(bits)))
    ratios = []
    for bits in candidates:
        tensor = sum(weights[i] * fourth[i, bit] for i, bit in enumerate(bits))
        measured = np.fft.fftn(tensor)[1, 1, 1, 2].real
        ratio = (measured - float(selectors[0])) / float(delta1)
        expected = sum(bit << i for i, bit in enumerate(bits))
        np.testing.assert_allclose(ratio, expected, rtol=0, atol=2e-11)
        ratios.append(ratio)
    return signals[0], candidates, np.array(ratios)


def main():
    signals, candidates, ratios = witness()
    blue, orange = "#006b9e", "#ac4600"
    matplotlib.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 7.4,
        "mathtext.fontset": "dejavusans",
        "axes.titlesize": 8.1,
        "axes.labelsize": 7.6,
        "axes.linewidth": 0.55,
        "xtick.labelsize": 6.8,
        "ytick.labelsize": 6.8,
        "pdf.fonttype": 42,
        "pdf.use14corefonts": False,
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(134 / 25.4, 62 / 25.4))
    fig.subplots_adjust(left=0.10, right=0.98, bottom=0.21, top=0.86,
                        wspace=0.50)
    for axis in (left, right):
        axis.spines[["top", "right"]].set_visible(False)
        axis.spines[["bottom", "left"]].set_color("#676767")
        axis.tick_params(direction="out", length=2.8, width=0.5, color="#676767")
        axis.set_axisbelow(True)

    left.set_title("(a)  Two cubic branches", loc="left", pad=7)
    positions = np.arange(5)
    left.plot(positions, signals[0], color=blue, marker="o", lw=1.25, ms=3.6,
              label=r"$(U,V)$")
    left.plot(positions, signals[1], color=orange, marker="s", ls="--", lw=1.1,
              ms=3.4, mfc="white", mew=0.95, label=r"$(U,\overline{V})$")
    left.set(xlabel="Site", ylabel="Signal value", xticks=positions,
             yticks=[1.2, 1.6, 2.0, 2.4, 2.8], xlim=(-0.12, 4.12), ylim=(1.12, 2.85))
    left.grid(axis="y", color="#d4d4d4", lw=0.4)
    left.legend(loc="upper right", frameon=False, fontsize=6.6, handlelength=2.4,
                handletextpad=0.45, columnspacing=0.8, ncol=2, borderpad=0)

    right.set_title("(b)  Quartic branch selection", loc="left", pad=7)
    rows = np.arange(len(candidates))
    right.hlines(rows[1:], 0, ratios[1:], color=orange, lw=0.8, alpha=0.7)
    right.plot(ratios[1:], rows[1:], ls="none", color=orange, marker="s",
               ms=3.3, mfc="white", mew=0.95)
    right.plot(0, 0, "o", color=blue, ms=4.0)
    subset_labels = []
    for bits in candidates:
        subset = ",".join(str(i + 1) for i, bit in enumerate(bits) if bit)
        subset_labels.append(r"$\{" + subset + r"\}$" if subset else r"$\varnothing$")
    right.set(yticks=rows, yticklabels=subset_labels, ylabel=r"Flipped labels $J$",
              xlabel=r"Quartic change $\Delta\langle T\rangle/\delta_1$",
              xticks=rows, ylim=(7.6, -0.6), xlim=(-0.3, 7.35))
    right.grid(axis="x", color="#d4d4d4", lw=0.4)
    right.tick_params(axis="y", length=0)
    fig.savefig(Path(__file__).with_suffix(".pdf"), metadata={
        "Title": "Five-site cubic branches and the quartic mixture selector",
        "CreationDate": None, "ModDate": None,
    })
    plt.close(fig)


if __name__ == "__main__":
    main()
