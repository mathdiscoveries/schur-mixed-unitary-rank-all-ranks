#!/usr/bin/env python3
"""Generate Section 1 Proof Architecture schematic."""

from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


# Coordinates are inches on an 11.0 x 2.75 canvas. The paper prints it at the
# full text width (about 7.1 in), so 9.4 pt here is about 6 pt on the page.
BODY = 9.4
BOX_W, BOX_H = 3.47, 1.17
COL = (0.06, 3.765, 7.47)
ROW = (1.55, 0.27)


def draw_box(ax, x, y, w, h, title, lines, fc, ec, title_color='#1B365D'):
    patch = FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0,rounding_size=0.07',
                           facecolor=fc, edgecolor=ec, linewidth=1.25)
    ax.add_patch(patch)
    ax.text(x + 0.09, y + h - 0.06, title, fontsize=10.2, fontweight='bold',
            color=title_color, va='top', ha='left')
    for k, line in enumerate(lines):
        ax.text(x + 0.09, y + h - 0.385 - 0.215 * k, line, fontsize=BODY,
                color='#1E293B', va='center', ha='left')


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'discovery_architecture.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
    })

    fig, ax = plt.subplots(figsize=(11.0, 2.75), dpi=300, facecolor='white')
    ax.set_position([0, 0, 1, 1])
    ax.set_xlim(0, 11.0)
    ax.set_ylim(0, 2.75)
    ax.axis('off')

    navy = '#1B365D'
    teal = '#0F766E'
    green = '#15803D'
    slate = '#475569'

    # Column 1
    draw_box(
        ax, COL[0], ROW[0], BOX_W, BOX_H,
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
        ax, COL[0], ROW[1], BOX_W, BOX_H,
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
        ax, COL[1], ROW[0], BOX_W, BOX_H,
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
        ax, COL[1], ROW[1], BOX_W, BOX_H,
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
        ax, COL[2], ROW[0], BOX_W, BOX_H,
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
        ax, COL[2], ROW[1], BOX_W, BOX_H,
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
    top, low = ROW[0] + BOX_H / 2, ROW[1] + BOX_H / 2
    gap = [(COL[c] + BOX_W, COL[c + 1]) for c in (0, 1)]
    for c in (0, 1):
        mid = COL[c] + BOX_W / 2
        ax.annotate('', xy=(mid, ROW[1] + BOX_H), xytext=(mid, ROW[0]), arrowprops=arrow_kw)
        ax.annotate('', xy=(gap[c][1], top - 0.25), xytext=(gap[c][0], low + 0.25), arrowprops=arrow_kw)
        ax.annotate('', xy=(gap[c][1], low), xytext=(gap[c][0], low), arrowprops=arrow_kw)
    ax.annotate('', xy=(gap[1][1], top + 0.1), xytext=(gap[1][0], top + 0.1), arrowprops=arrow_kw)

    ax.text(
        0.06, 0.12,
        'Scope: 126 Lean 4 declarations checked (0 sorry outside Challenge.lean, 0 native_decide, standard axioms only); 37 Sanity checks.',
        fontsize=BODY, fontweight='bold', color=navy, va='center', ha='left',
    )

    fig.savefig(out_png, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.03)
    plt.close(fig)
    print(f'WROTE {out_png.name}')


if __name__ == '__main__':
    main()
