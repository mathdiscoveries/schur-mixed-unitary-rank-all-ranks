#!/usr/bin/env python3
"""Generate Page-1 wide hero banner for `schur-mixed-unitary-rank-all-ranks`."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Polygon


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'hero_schur_all_ranks_banner.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    # Target wide aspect ratio ~3.7:1 (11.1 x 3.0 in at 300 DPI)
    fig = plt.figure(figsize=(11.1, 3.0), dpi=300, facecolor='white')
    gs = fig.add_gridspec(1, 3, width_ratios=[1.05, 1.38, 1.02], wspace=0.26,
                          left=0.045, right=0.985, top=0.86, bottom=0.17)

    navy = '#1B365D'
    gold = '#C58B2B'
    teal = '#0F766E'
    slate = '#475569'
    light_bg = '#F8FAFC'
    crimson = '#B91C1C'

    # ------------------------------------------------------------------
    # Panel A: Unit-circle fiber geometry |y| = |y + L| = 1 at t_0 = 1/2
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_facecolor(light_bg)
    ax_a.set_aspect('equal', adjustable='box')
    ax_a.set_xlim(-2.65, 1.35)
    ax_a.set_ylim(-1.78, 1.48)
    ax_a.axhline(0, color='#CBD5E1', lw=0.7, zorder=0)
    ax_a.axvline(0, color='#CBD5E1', lw=0.7, zorder=0)
    ax_a.set_title(r'A. Unit-Circle Fiber ($t_0 = \frac{1}{2}$)', fontsize=9.6,
                   fontweight='bold', color=navy, loc='left', pad=6)

    # Base unit circle |y| = 1
    ax_a.add_patch(Circle((0, 0), 1.0, fill=False, edgecolor=navy, lw=1.6, zorder=2))
    # Shifted circle for z_1 = 1: L = 3/2, center = -3/2
    L1 = 1.5
    ax_a.add_patch(Circle((-L1, 0), 1.0, fill=True, facecolor=(15/255, 118/255, 110/255, 0.08),
                          edgecolor=teal, lw=1.35, ls='--', zorder=1))
    d1 = 1j * L1 * np.sqrt(1.0 / L1**2 - 0.25)
    y1_p, y1_m = -L1 / 2 + d1, -L1 / 2 - d1
    ax_a.plot([y1_p.real, y1_m.real], [y1_p.imag, y1_m.imag], color=teal, lw=1.0, ls=':', zorder=3)
    ax_a.scatter([y1_p.real, y1_m.real], [y1_p.imag, y1_m.imag], color=teal, s=38,
                 edgecolor='white', linewidth=0.7, zorder=5)
    ax_a.scatter([-L1], [0], color=teal, s=18, marker='x', zorder=4)
    halo = dict(boxstyle='round,pad=0.14', facecolor='white', edgecolor='none', alpha=0.94)
    ax_a.text(y1_p.real - 0.92, y1_p.imag + 0.44, r'$y_+$ ($z_1\!=\!1$)',
              fontsize=7.0, color=teal, fontweight='bold', bbox=halo, zorder=6)
    ax_a.text(y1_m.real - 0.14, y1_m.imag - 0.44, r'$y_-$ ($z_1\!=\!1$)',
              fontsize=7.0, color=teal, fontweight='bold', bbox=halo, zorder=6)
    ax_a.text(-L1 - 0.96, 0.14, r'$-L_0=-\frac{3}{2}$', fontsize=6.8, color=teal)

    # Shifted circle for z_1 = omega: L = 1 + omega/2 = 3/4 + i*sqrt(3)/4
    L2 = 0.75 + 1j * np.sqrt(3.0) / 4.0
    ax_a.add_patch(Circle((-L2.real, -L2.imag), 1.0, fill=True, facecolor=(197/255, 139/255, 43/255, 0.08),
                          edgecolor=gold, lw=1.25, ls='-.', zorder=1))
    d2 = 1j * L2 * np.sqrt(1.0 / abs(L2)**2 - 0.25)
    y2_p, y2_m = -L2 / 2 + d2, -L2 / 2 - d2
    ax_a.scatter([y2_p.real, y2_m.real], [y2_p.imag, y2_m.imag], color=gold, s=34,
                 marker='s', edgecolor='white', linewidth=0.7, zorder=5)
    ax_a.text(y2_m.real + 0.18, y2_m.imag - 0.16, r'$z_1\!=\!\omega$',
              fontsize=6.9, color='#92400E', fontweight='bold', bbox=halo, zorder=6)
    ax_a.text(0.42, 1.08, r'$|y|=1$', fontsize=7.0, color=navy, fontweight='bold', bbox=halo, zorder=6)
    ax_a.text(-0.65, -1.73, r'$0 < |L_k| < 2 \Rightarrow 2$ roots / seed',
              fontsize=6.8, color=slate, ha='center', va='bottom',
              bbox=dict(boxstyle='round,pad=0.15', facecolor='white', edgecolor='#CBD5E1', lw=0.5, alpha=0.96), zorder=7)
    ax_a.set_xlabel(r'$\mathrm{Re}(y_0)$', fontsize=8.0, color='#1E293B')
    ax_a.set_ylabel(r'$\mathrm{Im}(y_0)$', fontsize=8.0, color='#1E293B', labelpad=1)
    ax_a.tick_params(labelsize=7.0)
    ax_a.set_xticks([-2, -1, 0, 1])
    ax_a.set_yticks([-1, 0, 1])

    # ------------------------------------------------------------------
    # Panel B: Optimal window [(r-1)^2 + 1, r^2 - r] for ALL integers r >= 3
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.set_facecolor(light_bg)
    ax_b.set_title(r'B. Quadratic Window for Every Integer $r \geq 3$', fontsize=9.6,
                   fontweight='bold', color=navy, loc='left', pad=6)

    r_cont = np.linspace(2.0, 10.4, 200)
    ax_b.plot(r_cont, r_cont**2 - r_cont + 1, color='#94A3B8', ls=':', lw=1.0,
              label=r'Girard et al. (2022) UB: $r^2-r+1$')
    ax_b.plot(r_cont, r_cont**2 - r_cont, color=navy, ls='--', lw=1.5,
              label=r'He (2026) UB: $r^2-r$')
    ax_b.fill_between(r_cont, (r_cont - 1)**2 + 1, r_cont**2 - r_cont,
                      where=(r_cont >= 3.0), color='#BFDBFE', alpha=0.45)

    r_primes = np.array([3, 5, 7])
    r_comps = np.array([4, 6, 8, 9, 10])
    ax_b.scatter(r_primes, (r_primes - 1)**2 + 1, color=teal, s=42, zorder=5,
                 edgecolor='white', lw=0.6,
                 label=r'Ours (prime $r$): $(r-1)^2+1$')
    ax_b.scatter(r_comps, (r_comps - 1)**2 + 1, color=crimson, s=48, marker='D',
                 edgecolor='white', lw=0.6, zorder=6,
                 label=r'Ours (composite $r$): $(r-1)^2+1$')

    r_lin = np.arange(3, 11)
    ax_b.plot(r_lin, 2 * r_lin - 2, color='#64748B', ls='-', lw=1.0, alpha=0.75,
              label=r'Linear ($2r-2$)')
    r_gs = np.array([3, 9])
    ax_b.plot(r_cont[r_cont >= 3], r_cont[r_cont >= 3] ** (np.log(4) / np.log(3)),
              color='#7C3AED', ls='-.', lw=1.05, alpha=0.85,
              label=r'Graph-Schur ($3^k\!\mapsto\!4^k$)')
    ax_b.scatter(r_gs, [4, 16], color='#7C3AED', s=20, marker='^',
                 edgecolor='white', lw=0.4, zorder=7)

    # Callout annotations for r = 4 (explicit witness) and r = 10
    ax_b.annotate('(4, 10) explicit', xy=(4.0, 11.4), xytext=(2.85, 28.5),
                  fontsize=7.0, fontweight='bold', color=crimson,
                  arrowprops=dict(arrowstyle='->', color=crimson, lw=0.9))
    ax_b.annotate('(6, 26)', xy=(6, 26), xytext=(6.25, 19.5),
                  fontsize=7.0, color=crimson)
    ax_b.annotate('(10, 82)', xy=(10, 82), xytext=(8.0, 86.0),
                  fontsize=7.1, fontweight='bold', color=crimson)
    # Enlarged inset: at r = 3 the values 6, 5 and 4 nearly coincide above
    ax_i = ax_b.inset_axes([8.4, 25.0, 1.9, 17.0], transform=ax_b.transData)
    r_in = np.linspace(2.75, 3.25, 40)
    ax_i.plot(r_in, r_in**2 - r_in, color=navy, ls='--', lw=1.1)
    ax_i.scatter([3], [5], color=teal, s=22, edgecolor='white', lw=0.4, zorder=5)
    ax_i.scatter([3], [4], color='#7C3AED', s=16, marker='^',
                 edgecolor='white', lw=0.3, zorder=5)
    ax_i.set_xlim(2.75, 3.25)
    ax_i.set_ylim(3.2, 7.4)
    ax_i.set_xticks([3])
    ax_i.set_yticks([4, 5, 6])
    ax_i.tick_params(labelsize=5.4, length=1.6, pad=1.2)
    ax_i.set_title('$r = 3$, enlarged', fontsize=5.8, color=navy, pad=1.6)
    ax_i.grid(True, color='#E2E8F0', lw=0.4)
    ax_i.set_axisbelow(True)
    ax_b.set_xlim(2.6, 10.45)
    ax_b.set_ylim(-2, 102)
    ax_b.set_xticks(range(3, 11))
    ax_b.set_xlabel(r'Choi rank $r$', fontsize=8.2, color='#1E293B')
    ax_b.set_ylabel(r'Mixed-unitary rank $N$', fontsize=8.2, color='#1E293B')
    ax_b.tick_params(labelsize=7.2)
    ax_b.grid(True, color='#E2E8F0', lw=0.55)
    ax_b.legend(loc='upper left', fontsize=6.2, frameon=True, facecolor='white',
                framealpha=0.94, edgecolor='#CBD5E1', borderpad=0.35, labelspacing=0.30)

    # ------------------------------------------------------------------
    # Panel C: r = 4 witness feasible octagon in scaled nullspace (X, Y)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[0, 2])
    ax_c.set_facecolor(light_bg)
    ax_c.set_title(r'C. $r = 4$ Witness Polygon ($N = 10$)', fontsize=9.6,
                   fontweight='bold', color=navy, loc='left', pad=6)

    rho = np.sqrt(39.0 / 7.0)
    u = np.array([1]*6 + [-1]*6, dtype=float)
    v = np.array([1, -1, 1, -1, rho, -rho, -1, 1, -rho, rho, -1, 1], dtype=float)
    w = np.arange(1, 13, dtype=float)

    # Plot the 12 boundary lines w_k + u_k X + v_k Y = 0
    xs = np.linspace(-7.0, 12.0, 300)
    for k in range(12):
        ys = -(w[k] + u[k] * xs) / v[k]
        col = '#94A3B8' if abs(v[k]) < 1.5 else '#CBD5E1'
        ax_c.plot(xs, ys, color=col, lw=0.65, zorder=1)

    # Compute exact feasible octagon vertices
    verts = []
    for i in range(12):
        for j in range(i + 1, 12):
            det = u[i] * v[j] - u[j] * v[i]
            if abs(det) < 1e-12:
                continue
            xv = (-w[i] * v[j] + w[j] * v[i]) / det
            yv = (-u[i] * w[j] + u[j] * w[i]) / det
            if np.all(w + u * xv + v * yv >= -1e-9):
                verts.append((xv, yv))
    cx = np.mean([p[0] for p in verts])
    cy = np.mean([p[1] for p in verts])
    verts.sort(key=lambda p: np.arctan2(p[1] - cy, p[0] - cx))
    poly = Polygon(verts, closed=True, facecolor='#CCFBF1', edgecolor=teal,
                   lw=1.55, alpha=0.88, zorder=3)
    ax_c.add_patch(poly)
    ax_c.scatter([p[0] for p in verts], [p[1] for p in verts], color=navy, s=26,
                 edgecolor='white', lw=0.5, zorder=5)
    ax_c.scatter([0.0], [0.0], color=crimson, s=62, marker='*', zorder=6)
    ax_c.text(0.45, 0.25, r'$w^*$', fontsize=7.6, fontweight='bold', color=crimson)
    ax_c.text(-5.2, -5.0, '8 vertices, all support 10\n0 triple intersections / 220',
              fontsize=6.35, color=navy, fontweight='bold',
              bbox=dict(boxstyle='round,pad=0.22', facecolor='white',
                        edgecolor='#CBD5E1', alpha=0.92))
    ax_c.set_xlim(-5.6, 11.2)
    ax_c.set_ylim(-5.8, 5.8)
    ax_c.set_xlabel(r'$X = 78\,c_1$ (even shift)', fontsize=8.0, color='#1E293B')
    ax_c.set_ylabel(r'$Y = 78\,c_2$ (odd shift)', fontsize=8.0, color='#1E293B', labelpad=1)
    ax_c.tick_params(labelsize=7.0)
    ax_c.grid(True, color='#E2E8F0', lw=0.45)

    fig.savefig(out_png, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)
    print(f'WROTE {out_png.name}')


if __name__ == '__main__':
    main()
