#!/usr/bin/env python3
"""Generate Section 1 Proof Architecture schematic."""

from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def draw_box(ax, x, y, w, h, title, lines, fc, ec, title_color='#1B365D'):
    patch = FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.08,rounding_size=0.16',
                           facecolor=fc, edgecolor=ec, linewidth=1.25)
    ax.add_patch(patch)
    ax.text(x + 0.18, y + h - 0.20, title, fontsize=7.9, fontweight='bold',
            color=title_color, va='top', ha='left')
    y_cur = y + h - 0.58
    for line in lines:
        ax.text(x + 0.18, y_cur, line, fontsize=7.0, color='#1E293B', va='top', ha='left')
        y_cur -= 0.37


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'discovery_architecture.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
    })

    fig, ax = plt.subplots(figsize=(11.0, 4.05), dpi=300, facecolor='white')
    ax.set_xlim(0, 16.9)
    ax.set_ylim(0, 7.25)
    ax.axis('off')

    navy = '#1B365D'
    teal = '#0F766E'
    green = '#15803D'
    slate = '#475569'

    ax.text(0.20, 6.92,
            r'Proof Architecture: Unconditional Quadratic Mixed-Unitary Rank $(r - 1)^2 + 1$ for Every $r \geq 3$',
            fontsize=10.2, fontweight='bold', color=navy, va='center')
    ax.text(0.20, 6.50,
            'All 6 of 6 tracked Lean 4 statements (v4.35.0) are proved unconditionally with zero external hypotheses (2 core theorems + 4 supporting results)',
            fontsize=7.65, color=slate, va='center')

    # Column 1
    draw_box(
        ax, 0.20, 3.92, 5.05, 2.15,
        '1. Lifted p = 3 Frame & Reduction',
        [
            r'• $m = r - 3$, $t_k = (k+1)/(r-2) \in (0, 1)$',
            r'• $T_r(z, y) = (z, y, F_3^* z, (y_k + z_0 + t_k z_1)_k)$',
            r'• Prop. 4: mixed-unitary $\leftrightarrow$ toroidal',
            r'• Support trap ($w>0$): $\mathrm{range}(B_w) = \mathrm{range}(T_r)$',
        ],
        fc='#EFF6FF', ec=navy,
    )
    draw_box(
        ax, 0.20, 1.32, 5.05, 2.15,
        '2. Exact Phase-Ray Classification',
        [
            r'• Seed $p = 3$: Vieta gives exactly $6$ chirps $z_{t,j}$',
            r'• $|y_k| = |y_k + L_k| = 1 \Rightarrow y_k = -\frac{L_k}{2} \pm d_k$',
            r'• Thm. 5: $6 \cdot 2^{r-3}$ distinct atoms,',
            r'  unimodular and exhaustive (no Haagerup input)',
        ],
        fc='#F0FDF4', ec=green, title_color='#14532D',
    )

    # Column 2
    draw_box(
        ax, 5.92, 3.92, 5.05, 2.15,
        '3. Three-Layer Span Dimension',
        [
            r'• Layer 1 (seed block $\pi_1$): $\dim = 5$',
            r'• Layer 2 (2-term flips, $M \mapsto M a_k$): $\dim = 5m$',
            r'• Layer 3 (4-term flips, $t_j \neq t_k$): $\dim = m(m-1)$',
            r'• Thm. 6: $\dim_{\mathbb{R}} \mathcal{H} = (r-1)^2 + 1$',
        ],
        fc='#F0FDFA', ec=teal,
    )
    draw_box(
        ax, 5.92, 1.32, 5.05, 2.15,
        '4. Frame Operators & Channel Ranks',
        [
            r'• $2r$ operators $q_\mu q_\mu^*$ span dim $2r - 1$',
            r'• Preimages span $\mathbb{C}^r \Rightarrow Y_w \succ 0$ for $w > 0$',
            r'• Prop. 7: $\mathrm{rank}(B_w) = r$ and',
            r'  $\mathrm{rank}(B_w \circ \bar{B}_w) = 2r - 1$ for all $w > 0$',
        ],
        fc='#EFF6FF', ec=navy,
    )

    # Column 3
    draw_box(
        ax, 11.64, 3.92, 5.05, 2.15,
        r'5a. All Integer Ranks $r \geq 3$',
        [
            r'• Moment-curve rational point avoids all affine',
            r'  hulls of $\leq (r-1)^2$ admissible atoms',
            r'• Carathéodory upper bound in dim $(r-1)^2 + 1$',
            r'• Thm. 1: $\exists\, w:\mathcal{S}_r\!\to\!\mathbb{Q}_{>0}$, $N = (r-1)^2 + 1$',
        ],
        fc='#F0FDF4', ec=green, title_color='#14532D',
    )
    draw_box(
        ax, 11.64, 1.32, 5.05, 2.15,
        '5b. Explicit Composite Witness r = 4',
        [
            r'• $w^* = (1, 2, \dots, 12)/78$ on $12$ lifted rays',
            r'• 2-D kernel $\mathrm{span}\{c_{\mathrm{even}}, c_{\mathrm{odd}}\}$, $\rho = \sqrt{39/7}$',
            r'• $0 / 220$ concurrent triples in $\mathbb{Z}[\rho]$',
            r'• Thm. 2: $8 \times 8$ channel, $r=4, s=7, N=10$',
        ],
        fc='#F0FDFA', ec=teal,
    )

    arrow_kw = dict(arrowstyle='-|>', color=slate, lw=1.35)
    ax.annotate('', xy=(2.72, 3.56), xytext=(2.72, 3.84), arrowprops=arrow_kw)
    ax.annotate('', xy=(5.82, 4.98), xytext=(5.34, 2.75), arrowprops=arrow_kw)
    ax.annotate('', xy=(5.82, 2.38), xytext=(5.34, 2.38), arrowprops=arrow_kw)
    ax.annotate('', xy=(8.44, 3.56), xytext=(8.44, 3.84), arrowprops=arrow_kw)
    ax.annotate('', xy=(11.54, 4.98), xytext=(11.06, 4.98), arrowprops=arrow_kw)
    ax.annotate('', xy=(11.54, 4.60), xytext=(11.06, 2.65), arrowprops=arrow_kw)
    ax.annotate('', xy=(11.54, 2.38), xytext=(11.06, 2.38), arrowprops=arrow_kw)

    ax.plot([0.20, 16.69], [0.94, 0.94], color='#CBD5E1', lw=0.9)
    ax.text(
        0.20, 0.64,
        'Verification scope: 126 Lean 4 declarations checked (0 sorry outside Challenge.lean, 0 native_decide, standard axioms only); 37 Sanity checks; 0 external hypotheses.',
        fontsize=7.25, fontweight='bold', color=navy, va='center', ha='left',
    )
    ax.text(
        0.20, 0.27,
        r'Remaining gap: paired with He (2026), $N_{\max}(r) \in [(r-1)^2 + 1,\, r^2 - r]$ of width $r - 2$ (e.g. $\{5, 6\}$ at $r = 3$, $[10, 12]$ at $r = 4$); closing that gap remains open.',
        fontsize=7.3, color='#475569', va='center', ha='left',
    )

    fig.savefig(out_png, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)
    print(f'WROTE {out_png.name}')


if __name__ == '__main__':
    main()
