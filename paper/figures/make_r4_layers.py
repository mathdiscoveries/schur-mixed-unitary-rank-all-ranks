#!/usr/bin/env python3
"""Generate Section 6 figure: 3-layer dimension stack and r = 4 polygon comparison."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon


def _feasible_polygon(w: np.ndarray, u: np.ndarray, v: np.ndarray) -> list[tuple[float, float]]:
    verts = []
    for i in range(12):
        for j in range(i + 1, 12):
            det = u[i] * v[j] - u[j] * v[i]
            if abs(det) < 1e-12:
                continue
            xv = (-w[i] * v[j] + w[j] * v[i]) / det
            yv = (-u[i] * w[j] + u[j] * w[i]) / det
            if np.all(w + u * xv + v * yv >= -1e-9):
                if not any(abs(xv - px) < 1e-7 and abs(yv - py) < 1e-7 for px, py in verts):
                    verts.append((xv, yv))
    cx = np.mean([p[0] for p in verts])
    cy = np.mean([p[1] for p in verts])
    verts.sort(key=lambda p: np.arctan2(p[1] - cy, p[0] - cx))
    return verts


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'r4_layers_and_nullspace.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(11.0, 2.42), dpi=300,
                                     facecolor='white',
                                     gridspec_kw={'width_ratios': [1.08, 1.0], 'wspace': 0.24})

    # Printed at 0.95 of the text width (about 6.7 in): 9.4 pt is about 5.8 pt.
    fig.subplots_adjust(left=0.06, right=0.995, top=0.90, bottom=0.19)
    navy = '#1B365D'
    teal = '#0F766E'
    gold = '#C58B2B'
    crimson = '#B91C1C'
    light_bg = '#F8FAFC'

    # ------------------------------------------------------------------
    # Panel A: Stacked 3-layer decomposition of dim_R H = (r - 1)^2 + 1
    # ------------------------------------------------------------------
    ax_a.set_facecolor(light_bg)
    rs = np.arange(3, 11)
    ms = rs - 3
    l1 = np.full_like(rs, 5)
    l2 = 5 * ms
    l3 = ms * (ms - 1)
    totals = l1 + l2 + l3

    ax_a.bar(rs, l1, color=navy, edgecolor='white', lw=0.7,
             label=r'Layer 1: seed block $\pi_1$ ($5$)')
    ax_a.bar(rs, l2, bottom=l1, color=teal, edgecolor='white', lw=0.7,
             label=r'Layer 2: cross block $\pi_2$ ($5m$)')
    ax_a.bar(rs, l3, bottom=l1 + l2, color=gold, edgecolor='white', lw=0.7,
             label=r'Layer 3: pairs $j < k$ ($m(m-1)$)')

    # Overlay He upper bound r^2 - r as subtle dashed step/markers
    ax_a.plot(rs, rs**2 - rs, color=crimson, marker='o', markersize=4.0, ls='--', lw=1.2,
              label=r'He (2026) upper bound $r^2 - r$')

    for r, tot, b1, b2 in zip(rs, totals, l1, l2):
        if r == 3:
            ax_a.text(r - 0.48, b1 / 2.0, f'{tot}', ha='right', va='center',
                      fontsize=9.4, fontweight='bold', color=navy)
        elif r == 4:
            ax_a.text(r, tot / 2.0, f'{tot}', ha='center', va='center',
                      fontsize=9.4, fontweight='bold', color='white')
        elif r == 5:
            ax_a.text(r, b1 + b2 / 2.0, f'{tot}', ha='center', va='center',
                      fontsize=9.4, fontweight='bold', color='white')
        elif r == 6:
            ax_a.text(r, b1 + b2 / 2.0, f'{tot}', ha='center', va='center',
                      fontsize=9.4, fontweight='bold', color='white')
        else:
            ax_a.text(r, tot - 3.2, f'{tot}', ha='center', va='top',
                      fontsize=9.4, fontweight='bold', color='white')

    ax_a.set_title(r'A. Three-Layer Decomposition of $\dim_{\mathbb{R}} \mathcal{H}$',
                   fontsize=11.0, fontweight='bold', color=navy, loc='left', pad=4)
    ax_a.set_xlabel(r'Choi rank $r$ ($m = r - 3$)', fontsize=9.8)
    ax_a.set_ylabel('Real dimension / rank', fontsize=9.8)
    ax_a.set_xticks(rs)
    ax_a.set_xlim(2.15, 10.6)
    ax_a.set_ylim(0, 102)
    ax_a.tick_params(labelsize=9.4)
    ax_a.grid(True, axis='y', color='#E2E8F0', lw=0.6)
    ax_a.set_axisbelow(True)
    ax_a.legend(loc='upper left', fontsize=9.4, frameon=True, facecolor='white',
                edgecolor='#CBD5E1', borderpad=0.25, labelspacing=0.2)

    # ------------------------------------------------------------------
    # Panel B: r = 4 feasible polygons in normalized (c_1, c_2):
    #          w* = (1..12)/78 (octagon, all supp 10) vs uniform 1/12 (supp 6)
    # ------------------------------------------------------------------
    ax_b.set_facecolor(light_bg)
    rho = np.sqrt(39.0 / 7.0)
    u = np.array([1]*6 + [-1]*6, dtype=float)
    v = np.array([1, -1, 1, -1, rho, -rho, -1, 1, -rho, rho, -1, 1], dtype=float)

    w_star = np.arange(1, 13, dtype=float) / 78.0
    w_unif = np.ones(12, dtype=float) / 12.0

    # Background zero-lines for w*
    xs = np.linspace(-0.08, 0.16, 200)
    for k in range(12):
        ys = -(w_star[k] + u[k] * xs) / v[k]
        ax_b.plot(xs, ys, color='#CBD5E1', lw=0.6, zorder=1)

    verts_star = _feasible_polygon(w_star, u, v)
    verts_unif = _feasible_polygon(w_unif, u, v)

    ax_b.add_patch(Polygon(verts_unif, closed=True, facecolor='#FEF3C7', edgecolor=gold,
                           lw=1.4, ls='--', alpha=0.72, zorder=2,
                           label=f'Uniform $1/12$ ({len(verts_unif)} vertices, min support $6$)'))
    ax_b.add_patch(Polygon(verts_star, closed=True, facecolor='#CCFBF1', edgecolor=teal,
                           lw=1.6, alpha=0.72, zorder=3,
                           label=f'$w^* = (1,\\dots,12)/78$ ({len(verts_star)} vertices, all support $10$)'))

    # Mark vertices with zero counts
    ax_b.scatter([p[0] for p in verts_star], [p[1] for p in verts_star],
                 color=navy, s=28, edgecolor='white', lw=0.5, zorder=5)
    # Highlight rational vertex (-3/2, 1/2)/78 if present
    rx, ry = -1.5 / 78.0, 0.5 / 78.0
    if np.all(w_star + u * rx + v * ry >= -1e-9):
        ax_b.scatter([rx], [ry], color=crimson, s=46, marker='s', edgecolor='white',
                     lw=0.6, zorder=6)
        ax_b.annotate(r'$(-3/2, 1/2)/78$' + '\n(zeros 0, 1)', xy=(rx, ry),
                      xytext=(-0.088, 0.040), fontsize=9.4, color=crimson,
                      fontweight='bold',
                      bbox=dict(boxstyle='round,pad=0.16', facecolor='white', edgecolor='none', alpha=0.88),
                      arrowprops=dict(arrowstyle='->', color=crimson, lw=0.85))
    ax_b.scatter([p[0] for p in verts_unif], [p[1] for p in verts_unif],
                 color='#92400E', s=24, marker='^', zorder=4)
    # Annotate uniform right vertex (1/12, 0) where 6 coordinates vanish at once!
    ax_b.annotate(r'$(1/12, 0)$' + '\n(6 zeros)', xy=(1.0 / 12.0, 0.0),
                  xytext=(0.104, 0.025), fontsize=9.4, color='#92400E',
                  bbox=dict(boxstyle='round,pad=0.16', facecolor='white', edgecolor='none', alpha=0.88),
                  arrowprops=dict(arrowstyle='->', color='#92400E', lw=0.8))

    ax_b.scatter([0.0], [0.0], color=navy, s=24, marker='+', lw=1.2, zorder=6)
    ax_b.set_xlim(-0.095, 0.145)
    ax_b.set_ylim(-0.098, 0.074)
    ax_b.set_title(r'B. $r = 4$ Feasible Polygons in $(c_1, c_2)$',
                   fontsize=11.0, fontweight='bold', color=navy, loc='left', pad=4)
    ax_b.set_xlabel(r'$c_1$ (coefficient of $c_{\mathrm{even}}$)', fontsize=9.8)
    ax_b.set_ylabel(r'$c_2$ (coefficient of $c_{\mathrm{odd}}$)', fontsize=9.8)
    ax_b.tick_params(labelsize=9.4)
    ax_b.grid(True, color='#E2E8F0', lw=0.5)
    ax_b.legend(loc='lower right', fontsize=9.4, frameon=True, facecolor='white',
                edgecolor='#CBD5E1', borderpad=0.25, labelspacing=0.2)

    fig.savefig(out_png, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.03)
    plt.close(fig)
    print(f'WROTE {out_png.name}')


if __name__ == '__main__':
    main()
