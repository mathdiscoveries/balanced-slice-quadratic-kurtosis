"""Generate the error-weights and deficit-decomposition body figure."""

# Standard Library
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


def weights_f(n: int) -> tuple[float, float, float, float]:
    """Positive combination weights (alpha, beta, gamma, delta) as floats."""
    u = n - 8
    d = n - 6
    alpha = 2 * (u**3 + 31 * u**2 + 270 * u + 708) / (3 * n * d * (n - 1))
    beta = 4 * (u**3 + 10 * u**2 + 24 * u + 24) / (3 * n * d * (n - 4))
    gamma = (3 * u**3 + 40 * u**2 + 148 * u + 120) / (n * d * (n - 4))
    poly = (
        2 * u**5 + 55 * u**4 + 587 * u**3 + 2966 * u**2 + 6740 * u + 4776
    )
    delta = 2 * poly / (n * d * (n - 4) * (n - 3) * (n - 1))
    return alpha, beta, gamma, delta


def slice_v(n: int, j: int) -> Fraction:
    m = n // 2
    return Fraction(4**j * comb(n - 2 * j, m - j), comb(n, m))


def weights_q(n: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    u = n - 8
    d = n - 6
    alpha = Fraction(
        2 * (u**3 + 31 * u**2 + 270 * u + 708), 3 * n * d * (n - 1)
    )
    beta = Fraction(
        4 * (u**3 + 10 * u**2 + 24 * u + 24), 3 * n * d * (n - 4)
    )
    gamma = Fraction(3 * u**3 + 40 * u**2 + 148 * u + 120, n * d * (n - 4))
    poly = (
        2 * u**5 + 55 * u**4 + 587 * u**3 + 2966 * u**2 + 6740 * u + 4776
    )
    delta = Fraction(2 * poly, n * d * (n - 4) * (n - 3) * (n - 1))
    return alpha, beta, gamma, delta


def channels_m4(raw: list[list[int]]) -> list[float]:
    """Exact four nonnegative kurtosis-deficit channels on Omega_4."""
    n = 8
    l_row = [Fraction(sum(raw[i])) for i in range(n)]
    big_l = sum(l_row) / (2 * (n - 1))
    u = [-(l_row[i] - big_l) / (n - 2) for i in range(n)]
    a = [
        [
            Fraction(raw[i][j]) + u[i] + u[j] if i != j else Fraction(0)
            for j in range(n)
        ]
        for i in range(n)
    ]
    b = [[sum(a[i][k] * a[k][j] for k in range(n)) for j in range(n)]
         for i in range(n)]
    r = [b[i][i] for i in range(n)]
    s = sum(r)
    big_r = sum(ri * ri for ri in r)
    big_u = sum(b[i][j]**2 for i in range(n) for j in range(n))
    big_f = sum(a[i][j]**4 for i in range(n) for j in range(n))
    big_t = sum(a[i][j]**2 * b[i][j] for i in range(n) for j in range(n))

    e_h = (
        big_r - big_f + 2 * big_t
        - (big_u - big_r - 4 * big_t + 4 * big_f) / (n - 4)
        + 9 * big_r / ((n - 4) * (n - 3))
        - 3 * s * s / ((n - 4) * (n - 3) * (n - 2))
    )
    e_w = (
        big_r - big_f - big_t
        - (big_u - big_r + 2 * big_t + big_f) / (n - 1)
    )
    big_n = n - 1
    e_z = Fraction(big_n**2 - 3 * big_n + 3, big_n * (big_n - 1)) * s * s - big_u
    err_j = big_r - s * s / n

    al, be, ga, de = weights_q(n)
    v2 = slice_v(n, 2)
    v4 = slice_v(n, 4)
    scale = 4 * v4 / (v2 * v2 * s * s)
    return [
        float(scale * al * e_h),
        float(scale * be * e_w),
        float(scale * ga * e_z),
        float(scale * de * err_j),
    ]


def block_raw(n: int, length: int) -> list[list[int]]:
    return [
        [1 if (i != j and i < length and j < length) else 0 for j in range(n)]
        for i in range(n)
    ]


def main() -> None:
    plt.rcParams.update({
        'font.family': 'serif',
        'font.size': 9.2,
        'axes.titlesize': 10.0,
        'axes.labelsize': 9.2,
        'xtick.labelsize': 8.3,
        'ytick.labelsize': 8.3,
        'legend.fontsize': 7.8,
        'axes.linewidth': 0.8,
        'mathtext.fontset': 'cm',
    })

    navy = '#1B365D'
    teal = '#0F766E'
    amber = '#B45309'
    crimson = '#991B1B'
    light_bg = '#F8FAFC'

    fig, (ax1, ax2) = plt.subplots(
        1,
        2,
        figsize=(9.8, 3.05),
        gridspec_kw={'width_ratios': [1.18, 1.06], 'wspace': 0.24},
    )
    fig.patch.set_facecolor('white')

    # --- Panel (a): Positive weights alpha, beta, gamma, delta vs n = 2m ---
    ns = np.arange(8, 42, 2)
    ws = np.array([weights_f(int(n)) for n in ns])
    ax1.set_facecolor(light_bg)
    ax1.plot(ns, ws[:, 3], color=crimson, lw=1.9, marker='^', ms=3.5,
             markevery=2)
    ax1.plot(ns, ws[:, 2], color=teal, lw=1.9, marker='s', ms=3.5,
             markevery=2)
    ax1.plot(ns, ws[:, 1], color=amber, lw=1.9, marker='D', ms=3.3,
             markevery=2)
    ax1.plot(ns, ws[:, 0], color=navy, lw=1.9, marker='o', ms=3.5,
             markevery=2)
    ax1.axhline(0.0, color='#334155', lw=0.8)

    # Direct right-edge curve labels (zero legend clutter).
    x_lbl = 40.9
    ax1.text(x_lbl, ws[-1, 3], r'$\delta(n)$ on $J$ ($\to 4$)',
             color=crimson, fontsize=8.0, va='center', ha='left')
    ax1.text(x_lbl, ws[-1, 2], r'$\gamma(n)$ on $E_Z$ ($\to 3$)',
             color=teal, fontsize=8.0, va='center', ha='left')
    ax1.text(x_lbl, ws[-1, 1] + 0.16, r'$\beta(n)$ on $E_W$ ($\to 4/3$)',
             color=amber, fontsize=8.0, va='center', ha='left')
    ax1.text(x_lbl, ws[-1, 0] - 0.16, r'$\alpha(n)$ on $E_H$ ($\to 2/3$)',
             color=navy, fontsize=8.0, va='center', ha='left')

    ax1.set_xlim(7.0, 59.8)
    ax1.set_xticks([8, 16, 24, 32, 40])
    ax1.set_ylim(-0.1, 5.1)
    ax1.set_xlabel(r'Slice dimension $n = 2m \geq 8$')
    ax1.set_ylabel(r'Master-identity weight')
    ax1.set_title(r'(a) Positive weights in identity (6)', pad=7)
    ax1.grid(True, linestyle=':', alpha=0.45, color='#94A3B8')

    # --- Panel (b): Stacked deficit breakdown across Omega_4 benchmarks ---
    pert_raw = block_raw(8, 4)
    for k, i in enumerate((0, 1, 4, 5)):
        j = (0, 1, 4, 5)[(k + 1) % 4]
        pert_raw[i][j] += (-1)**k
        pert_raw[j][i] = pert_raw[i][j]
    dense_raw = [
        [((i + j + 1)**2 + 3 * i * j) % 17 - 8 if i != j else 0
         for j in range(8)]
        for i in range(8)
    ]

    labels = [
        'Single\npair',
        'Dense\nform',
        '3-block\n(|S|=3)',
        '4-cycle\npert.',
        'Half-slice\n(|S|=4)',
    ]
    mats = [
        block_raw(8, 2),
        dense_raw,
        block_raw(8, 3),
        pert_raw,
        block_raw(8, 4),
    ]
    data = np.array([channels_m4(mat) for mat in mats])  # shape (5, 4)
    x = np.arange(len(labels))
    bottom = np.zeros(len(labels))
    ch_names = [
        r'$\Delta_{\alpha E_H}$ (sym. triples)',
        r'$\Delta_{\beta E_W}$ (antisym. triples)',
        r'$\Delta_{\gamma E_Z}$ (spectral)',
        r'$\Delta_{\delta J}$ (row variance)',
    ]
    ch_colors = [navy, amber, teal, crimson]

    ax2.set_facecolor(light_bg)
    for idx in range(4):
        ax2.bar(
            x,
            data[:, idx],
            bottom=bottom,
            width=0.58,
            color=ch_colors[idx],
            alpha=0.88,
            edgecolor='#0F172A',
            linewidth=0.55,
            label=ch_names[idx],
            zorder=3,
        )
        bottom += data[:, idx]

    for i, total in enumerate(bottom):
        txt = '0 (sharp)' if total < 1e-9 else f'{total:.2f}'
        ax2.text(
            x[i],
            total + 0.28,
            txt,
            ha='center',
            va='bottom',
            fontsize=7.8,
            color='#0F172A',
            fontweight='bold' if total < 1e-9 else 'normal',
        )

    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylim(0.0, 12.6)
    ax2.set_ylabel(r'Kurtosis deficit $M_4/M_2^2 - \mathbb{E}[Q^4]/\mathbb{E}[Q^2]^2$')
    ax2.set_title(r'(b) Error-channel deficit on $\Omega_4$ ($m=4$)', pad=7)
    ax2.grid(True, axis='y', linestyle=':', alpha=0.45, color='#94A3B8')
    ax2.legend(loc='upper right', frameon=True, facecolor='white', framealpha=0.92)

    out_path = Path(__file__).resolve().with_suffix('.png')
    fig.savefig(out_path, dpi=300, bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)
    print(f'Wrote {out_path}')


if __name__ == '__main__':
    main()
