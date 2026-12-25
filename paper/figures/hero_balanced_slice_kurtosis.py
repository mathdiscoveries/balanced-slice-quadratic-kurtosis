"""Generate the publication-grade hero graphic for balanced-slice kurtosis."""

# Standard Library
from fractions import Fraction
from math import comb
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


def extremal_kurtosis(m: int) -> float:
    """Exact rational M_4(m) / M_2(m)^2 converted to float."""
    denom = comb(2 * m, m)
    m2 = Fraction(0)
    m4 = Fraction(0)
    for k in range(m + 1):
        bk = Fraction((2 * k - m)**2) - Fraction(m * m, 2 * m - 1)
        w = comb(m, k)**2
        m2 += w * bk**2
        m4 += w * bk**4
    m2 /= denom
    m4 /= denom
    return float(m4 / (m2 * m2))


def block_kurtosis(m: int, length: int) -> float:
    """Exact kurtosis of centered squared sum over a subset of size length."""
    n = 2 * m
    s2 = Fraction(0)
    s4 = Fraction(0)
    denom = comb(n, m)
    for k in range(length + 1):
        cnt = comb(length, k) * comb(n - length, m - k)
        if cnt == 0:
            continue
        val = Fraction((2 * k - length)**2) - Fraction(
            length * (n - length), n - 1
        )
        s2 += cnt * val**2
        s4 += cnt * val**4
    return float((s4 / denom) / (s2 / denom)**2)


def main() -> None:
    plt.rcParams.update({
        'font.family': 'serif',
        'font.size': 9.5,
        'axes.titlesize': 10.2,
        'axes.labelsize': 9.5,
        'xtick.labelsize': 8.5,
        'ytick.labelsize': 8.5,
        'legend.fontsize': 8.0,
        'axes.linewidth': 0.8,
        'mathtext.fontset': 'cm',
    })

    navy = '#1B365D'
    teal = '#0F766E'
    amber = '#B45309'
    slate = '#64748B'
    crimson = '#991B1B'
    light_bg = '#F8FAFC'

    fig, (ax1, ax2) = plt.subplots(
        1,
        2,
        figsize=(11.4, 2.72),
        gridspec_kw={'width_ratios': [1.38, 1.0], 'wspace': 0.24},
    )
    fig.patch.set_facecolor('white')

    # --- Panel (a): Exact sharp kurtosis curve vs sub-extremal families ---
    ms = list(range(4, 31))
    k_max = [extremal_kurtosis(m) for m in ms]
    k_m_minus_1 = [block_kurtosis(m, m - 1) for m in ms]
    k_half = [block_kurtosis(m, max(2, m // 2)) for m in ms]
    k_pair = [block_kurtosis(m, 2) for m in ms]

    ax1.set_facecolor(light_bg)
    ax1.axhline(15.0, color=crimson, linestyle='--', linewidth=1.1, zorder=2)
    ax1.text(
        29.8,
        15.32,
        r'Centered $\chi_1^2$ asymptote $= 15$',
        color=crimson,
        fontsize=8.2,
        ha='right',
        va='bottom',
    )

    ax1.plot(
        ms,
        k_max,
        color=navy,
        linewidth=2.1,
        marker='o',
        markersize=3.6,
        label=r'Sharp maximum $M_4/M_2^2$ ($|S|=m$)',
        zorder=4,
    )
    ax1.plot(
        ms,
        k_m_minus_1,
        color=teal,
        linewidth=1.5,
        linestyle='-',
        marker='s',
        markersize=2.8,
        markevery=2,
        label=r'Sub-extremal block ($|S|=m-1$)',
        zorder=3,
    )
    ax1.plot(
        ms,
        k_half,
        color=amber,
        linewidth=1.35,
        linestyle='-.',
        label=r'Quarter-slice block ($|S|=\lfloor m/2\rfloor$)',
        zorder=3,
    )
    ax1.plot(
        ms,
        k_pair,
        color=slate,
        linewidth=1.25,
        linestyle=':',
        label=r'Single pair ($x_1 x_2 + \frac{1}{2m-1}$)',
        zorder=3,
    )

    # Highlight the non-monotone boundary dip at m = 4 -> 5.
    ax1.scatter([4, 5], [k_max[0], k_max[1]], color=[crimson, amber], s=36, zorder=5)
    ax1.annotate(
        r'$m=4$: $1675/144 \approx 11.63$',
        xy=(4, k_max[0]),
        xytext=(3.45, 13.92),
        fontsize=7.35,
        color=crimson,
        arrowprops={'arrowstyle': '->', 'color': crimson, 'lw': 0.85},
    )
    ax1.annotate(
        r'$m=5$ dip: $1407/125 = 11.256$',
        xy=(5, k_max[1]),
        xytext=(12.1, 14.18),
        fontsize=7.35,
        color=amber,
        arrowprops={
            'arrowstyle': '->',
            'color': amber,
            'lw': 0.88,
            'connectionstyle': 'arc3,rad=0.14',
        },
    )

    ax1.set_xlim(3.2, 30.8)
    ax1.set_ylim(0.5, 17.6)
    ax1.set_xlabel(r'Half-length $m$ (slice dimension $n = 2m$)')
    ax1.set_ylabel(r'Kurtosis $\mathbb{E}[Q(X)^4] / \mathbb{E}[Q(X)^2]^2$')
    ax1.set_title(r'(a) Sharp upper bound vs. sub-extremal forms', pad=7)
    ax1.grid(True, linestyle=':', alpha=0.45, color='#94A3B8')
    ax1.legend(
        loc='lower right',
        bbox_to_anchor=(0.99, 0.12),
        fontsize=7.35,
        labelspacing=0.28,
        frameon=True,
        facecolor='white',
        framealpha=0.94,
    )

    # --- Panel (b): Extremal half-slice distribution on Omega_4 (70 vectors) ---
    ax2.set_facecolor(light_bg)
    distinct_x = np.array([-16.0 / 7.0, 12.0 / 7.0, 96.0 / 7.0])
    distinct_p = np.array([36.0 / 70.0, 32.0 / 70.0, 2.0 / 70.0])
    distinct_c = [navy, teal, crimson]
    ax2.bar(
        distinct_x,
        distinct_p,
        width=2.05,
        color=distinct_c,
        alpha=0.88,
        edgecolor='#0F172A',
        linewidth=0.75,
        zorder=3,
    )
    ax2.axvline(0.0, color=slate, linestyle='--', linewidth=0.9, zorder=2)

    ax2.text(
        distinct_x[0],
        distinct_p[0] + 0.025,
        r'$k=2$' + '\n' + r'$36/70$' + '\n' + r'$(-16/7)$',
        ha='center',
        va='bottom',
        fontsize=7.8,
        color=navy,
    )
    ax2.text(
        distinct_x[1] + 1.25,
        distinct_p[1] + 0.025,
        r'$k\in\{1,3\}$' + '\n' + r'$32/70$ total' + '\n' + r'$(+12/7)$',
        ha='center',
        va='bottom',
        fontsize=7.8,
        color=teal,
    )
    ax2.annotate(
        r'$k\in\{0,4\}$: $2/70$ total' + '\n' + r'at $b_0=b_4=+96/7$',
        xy=(distinct_x[2], distinct_p[2] + 0.008),
        xytext=(10.2, 0.26),
        fontsize=7.8,
        color=crimson,
        ha='center',
        arrowprops={'arrowstyle': '->', 'color': crimson, 'lw': 0.85},
    )

    ax2.set_xlim(-5.4, 16.5)
    ax2.set_ylim(0.0, 0.74)
    ax2.set_xlabel(r'Centered half-slice value $b_k = (2k-4)^2 - 16/7$')
    ax2.set_ylabel(r'Probability on $\Omega_4$ ($70$ vectors)')
    ax2.set_title(r'(b) Extremal law on $\Omega_4$ ($M_4/M_2^2 = 1675/144$)', pad=7)
    ax2.grid(True, linestyle=':', alpha=0.45, color='#94A3B8')

    out_path = Path(__file__).resolve().with_suffix('.png')
    fig.savefig(out_path, dpi=300, bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)
    print(f'Wrote {out_path}')


if __name__ == '__main__':
    main()
