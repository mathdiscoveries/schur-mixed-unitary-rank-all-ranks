#!/usr/bin/env python3
"""Hermetic verification script for `schur-mixed-unitary-rank-all-ranks`.

Uses pure Python stdlib only (zero third-party imports; zero reads of `.tex`,
`.pdf`, `paper.toml`, or `claims.*`) and recomputes from first principles:
1. Exact Q(i, omega) arithmetic for the p = 3 MUB seed: all 6 cyclic 3-roots,
   exact unimodularity of all 36 entries of the six frame images Q_3^* z_{t,j},
   exact lag-1 cyclic autocorrelation vanishing, exact Q-rank 5, and exact
   integer eigenbasis verification of the 6 x 6 seed projector Gram matrix
   (eigenvalues 18, 9 x 4, 0).
2. Exact arithmetic in Q(i, sqrt(3), sqrt(7), sqrt(13)) for the composite-rank
   r = 4 (m = 1, t_0 = 1/2) witness w* = (1, 2, ..., 12)/78: exact unimodularity
   of all 12 * 8 = 96 entries, exact kernel relations sum c_even E_k = 0 and
   sum c_odd E_k = 0, exact non-concurrency over all C(12, 3) = 220 unordered
   triples (covering all 1,320 distinct ordered triples by symmetry) in Z[rho]
   with rho = sqrt(39/7), exact Q(sqrt(273)) enumeration of all 8 feasible
   vertices and 8 irredundant facets of the weight octagon {78 w* + X c_even +
   Y c_odd >= 0} (every vertex of support 10, 2 purely rational vertices at
   (X, Y) = (-3/2, 1/2) and (15/2, -1/2), where (X, Y) = 78 (c_1, c_2), 4 redundant atoms {2, 3, 10, 11}), and exact
   comparison against uniform weights w_unif = 1/12 (4 vertices, min support 6).
3. Scaling and numerical corroboration for every integer Choi rank r in
   {3, 4, 5, 6, 7, 8, 9, 10}: exact combinatorics of 6 * 2^(r - 3) atoms and
   the 3-layer decomposition 5 + 5m + m(m - 1) = (r - 1)^2 + 1, unimodularity
   within 1e-12 (outward-safe ceiling emitted), pairwise Frobenius atom
   separation min_{a < b} ||E_a - E_b||_F across all pairs, real span dimension
   (r - 1)^2 + 1 via pivoted Cholesky on the r^2 x r^2 Hermitian covariance
   matrix, floating-point Hermitian Cholesky checks of Choi rank r and
   operator-system dimension 2r - 1 for strictly positive rational sample
   weights w_k proportional to k + 1, and r = 5 uniform-weight support collapse
   within its 7-dimensional nullspace.
"""

from __future__ import annotations

# Standard Library
import cmath
from fractions import Fraction
import itertools
import math

# First Party
from ouropen_emit import Emitter, format_tex_int


# ---------------------------------------------------------------------------
# 1. Exact Q(sqrt(d)) arithmetic with exact integer sign testing (d > 0)
# ---------------------------------------------------------------------------
class QuadReal:
    """Exact element a + b*sqrt(D) in Q(sqrt(D)) for D = 273 = 3*7*13."""

    D = 273
    __slots__ = ('a', 'b')

    def __init__(self, a=0, b=0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QuadReal):
            return NotImplemented
        return self.a == other.a and self.b == other.b

    def __add__(self, other: QuadReal) -> QuadReal:
        return QuadReal(self.a + other.a, self.b + other.b)

    def __sub__(self, other: QuadReal) -> QuadReal:
        return QuadReal(self.a - other.a, self.b - other.b)

    def __neg__(self) -> QuadReal:
        return QuadReal(-self.a, -self.b)

    def __mul__(self, other: QuadReal) -> QuadReal:
        return QuadReal(
            self.a * other.a + self.D * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def inv(self) -> QuadReal:
        norm = self.a * self.a - self.D * self.b * self.b
        if norm == 0:
            raise ZeroDivisionError('Cannot invert zero in Q(sqrt(273))')
        return QuadReal(self.a / norm, -self.b / norm)

    def __truediv__(self, other: QuadReal) -> QuadReal:
        return self * other.inv()

    def sign(self) -> int:
        """Exact sign in {-1, 0, +1} since sqrt(273) is irrational."""
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        lhs = a * a
        rhs = self.D * b * b
        if a > 0:
            return 1 if lhs > rhs else -1
        return 1 if rhs > lhs else -1

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(self.D)

    def fmt_tex(self) -> str:
        """Format a + b*sqrt(273) cleanly using rho = sqrt(39/7) = sqrt(273)/7."""
        c0 = self.a
        c1 = self.b * 7  # since sqrt(273) = 7 * sqrt(39/7) = 7 * rho
        def _frac_str(f: Fraction, include_one: bool = True) -> str:
            af = abs(f)
            if af.denominator == 1:
                if af.numerator == 1 and not include_one:
                    return ''
                return str(af.numerator)
            return f'\\frac{{{af.numerator}}}{{{af.denominator}}}'

        if c1 == 0:
            return ('-' if c0 < 0 else '') + _frac_str(c0)
        if c0 == 0:
            return ('-' if c1 < 0 else '') + _frac_str(c1, False) + '\\rho'
        s0 = ('-' if c0 < 0 else '') + _frac_str(c0)
        op = '+' if c1 > 0 else '-'
        s1 = _frac_str(c1, False) + '\\rho'
        return f'{s0} {op} {s1}'


# ---------------------------------------------------------------------------
# 2. Exact Q(sqrt(3), sqrt(7), sqrt(13), i) arithmetic (16-dim over Q)
#    Basis indexed by bitmask m in 0..15:
#      bit 0: sqrt(3)  (sq = 3)
#      bit 1: sqrt(7)  (sq = 7)
#      bit 2: sqrt(13) (sq = 13)
#      bit 3: i        (sq = -1)
# ---------------------------------------------------------------------------
_RAD_SQ = (3, 7, 13, -1)
_MUL_TABLE: list[list[tuple[int, int]]] = []
for _m1 in range(16):
    _row = []
    for _m2 in range(16):
        _common = _m1 & _m2
        _factor = 1
        for _bit in range(4):
            if (_common >> _bit) & 1:
                _factor *= _RAD_SQ[_bit]
        _row.append((_m1 ^ _m2, _factor))
    _MUL_TABLE.append(_row)


class Alg16:
    """Exact element of Q(sqrt(3), sqrt(7), sqrt(13), i)."""

    __slots__ = ('c',)

    def __init__(self, coeffs: tuple[Fraction, ...]) -> None:
        self.c = coeffs

    @staticmethod
    def rat(q: int | Fraction) -> Alg16:
        arr = [Fraction(0)] * 16
        arr[0] = Fraction(q)
        return Alg16(tuple(arr))

    @staticmethod
    def basis(mask: int, q: int | Fraction = 1) -> Alg16:
        arr = [Fraction(0)] * 16
        arr[mask] = Fraction(q)
        return Alg16(tuple(arr))

    def is_zero(self) -> bool:
        return all(x == 0 for x in self.c)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Alg16):
            return NotImplemented
        return self.c == other.c

    def __add__(self, other: Alg16) -> Alg16:
        return Alg16(tuple(x + y for x, y in zip(self.c, other.c)))

    def __sub__(self, other: Alg16) -> Alg16:
        return Alg16(tuple(x - y for x, y in zip(self.c, other.c)))

    def __neg__(self) -> Alg16:
        return Alg16(tuple(-x for x in self.c))

    def scale(self, q: int | Fraction) -> Alg16:
        fq = Fraction(q)
        return Alg16(tuple(x * fq for x in self.c))

    def conj(self) -> Alg16:
        return Alg16(tuple(-self.c[m] if (m & 8) else self.c[m] for m in range(16)))

    def __mul__(self, other: Alg16) -> Alg16:
        out = [Fraction(0)] * 16
        ca, cb = self.c, other.c
        for m1 in range(16):
            x = ca[m1]
            if x == 0:
                continue
            trow = _MUL_TABLE[m1]
            for m2 in range(16):
                y = cb[m2]
                if y == 0:
                    continue
                tgt, fac = trow[m2]
                out[tgt] += x * y * fac
        return Alg16(tuple(out))

    def norm_sq(self) -> Alg16:
        return self * self.conj()


# ---------------------------------------------------------------------------
# 3. Pure-Python linear algebra helpers (numerical cross-checks)
# ---------------------------------------------------------------------------
def pivoted_cholesky_rank(mat: list[list[float]], tol: float) -> tuple[int, float, float]:
    """Return (rank, min_accepted_pivot, max_remaining_diag) for real PSD mat."""
    n = len(mat)
    diag = [mat[i][i] for i in range(n)]
    used = [False] * n
    factors: list[list[float]] = []
    pivots: list[float] = []
    for _ in range(n):
        best_i = -1
        best_v = -1.0
        for i in range(n):
            if not used[i] and diag[i] > best_v:
                best_v = diag[i]
                best_i = i
        if best_i < 0 or best_v <= tol:
            break
        used[best_i] = True
        piv = math.sqrt(best_v)
        pivots.append(best_v)
        col = [0.0] * n
        for j in range(n):
            s = mat[j][best_i]
            for f in factors:
                s -= f[j] * f[best_i]
            col[j] = s / piv
        factors.append(col)
        for j in range(n):
            if not used[j]:
                diag[j] -= col[j] * col[j]
    rem = max((diag[i] for i in range(n) if not used[i]), default=0.0)
    min_piv = min(pivots) if pivots else 0.0
    return len(pivots), min_piv, max(rem, 0.0)


def hermitian_cholesky_rank(mat: list[list[complex]], tol: float) -> tuple[int, float, float]:
    """Return (rank, min_accepted_pivot, max_remaining_diag) for complex PSD mat."""
    n = len(mat)
    diag = [mat[i][i].real for i in range(n)]
    used = [False] * n
    factors: list[list[complex]] = []
    pivots: list[float] = []
    for _ in range(n):
        best_i = -1
        best_v = -1.0
        for i in range(n):
            if not used[i] and diag[i] > best_v:
                best_v = diag[i]
                best_i = i
        if best_i < 0 or best_v <= tol:
            break
        used[best_i] = True
        piv = math.sqrt(best_v)
        pivots.append(best_v)
        col = [0j] * n
        for j in range(n):
            s = mat[j][best_i]
            for f in factors:
                s -= f[j] * f[best_i].conjugate()
            col[j] = s / piv
        factors.append(col)
        for j in range(n):
            if not used[j]:
                diag[j] -= (col[j].real * col[j].real + col[j].imag * col[j].imag)
    rem = max((diag[i] for i in range(n) if not used[i]), default=0.0)
    min_piv = min(pivots) if pivots else 0.0
    return len(pivots), min_piv, max(rem, 0.0)


def rational_rank(rows: list[list[Fraction]]) -> int:
    """Exact rank of a matrix over Q via Gaussian elimination."""
    if not rows:
        return 0
    m = [r[:] for r in rows]
    nr, nc = len(m), len(m[0])
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        for j in range(c, nc):
            m[r][j] /= pv
        for i in range(r + 1, nr):
            fac = m[i][c]
            if fac != 0:
                for j in range(c, nc):
                    m[i][j] -= fac * m[r][j]
        r += 1
    return r


def main() -> None:
    em = Emitter()

    # Exact constants in Alg16
    a0 = Alg16.rat(0)
    a1 = Alg16.rat(1)
    s3 = Alg16.basis(1)      # sqrt(3)
    s7 = Alg16.basis(2)      # sqrt(7)
    s13 = Alg16.basis(4)     # sqrt(13)
    ii = Alg16.basis(8)      # i
    s39 = s3 * s13           # sqrt(39)
    rho_a = (s39 * s7).scale(Fraction(1, 7))  # sqrt(39/7) = sqrt(273)/7
    em.check('exact_rho_sq', rho_a * rho_a == Alg16.rat(Fraction(39, 7)), 'rho^2 == 39/7')

    omega = Alg16.rat(Fraction(-1, 2)) + (ii * s3).scale(Fraction(1, 2))
    omega_pows = [a1, omega, omega * omega]
    em.check('omega_cube', omega * omega * omega == a1, 'omega^3 == 1')
    em.check('omega_sum', a1 + omega + omega * omega == a0, '1 + omega + omega^2 == 0')

    # -----------------------------------------------------------------------
    # Part 1: Exact p = 3 seed verification
    # -----------------------------------------------------------------------
    seeds = []  # (t in {0,1}, j in {0,1,2}, z in Alg16^3)
    for t in range(2):
        for j in range(3):
            z = [omega_pows[((t + 1) * ell * ell + j * ell) % 3] for ell in range(3)]
            seeds.append((t, j, z))

    # Verify F_3^* z is unimodular for all 6 seeds (36 entries total)
    inv_s3 = s3.scale(Fraction(1, 3))
    seed_entries_checked = 0
    for t, j, z in seeds:
        for ell in range(3):
            em.check(f'seed_z_norm_{t}_{j}_{ell}', z[ell].norm_sq() == a1)
            seed_entries_checked += 1
        # Lag-1 autocorrelation
        ac = z[0] * z[1].conj() + z[1] * z[2].conj() + z[2] * z[0].conj()
        em.check(f'seed_ac1_{t}_{j}', ac.is_zero())
        for k in range(3):
            fkz = a0
            for ell in range(3):
                fkz = fkz + omega_pows[(-k * ell) % 3] * z[ell]
            fkz = fkz * inv_s3
            em.check(f'seed_f_norm_{t}_{j}_{k}', fkz.norm_sq() == a1)
            seed_entries_checked += 1

    # Verify all 3^2 = 9 normalized pairs (1, u, v) with u, v in {1, omega, omega^2}:
    # exactly 6 have vanishing lag-1 autocorrelation, matching the 6 chirps.
    biunim_count = 0
    for p1 in range(3):
        for p2 in range(3):
            z = [a1, omega_pows[p1], omega_pows[p2]]
            ac = z[0] * z[1].conj() + z[1] * z[2].conj() + z[2] * z[0].conj()
            if ac.is_zero():
                biunim_count += 1
    em.check('p3_biunim_count', biunim_count == 6 and seed_entries_checked == 36)
    em.emit('p3SeedEntriesCount', seed_entries_checked,
            note='Total entries of the 6 lifted p = 3 seed vectors (6 x 6 = 36)')

    # Verify real span dimension 5 of the 6 seed projectors z z^* in R-span
    # Every entry lies in the subfield Q(sqrt(3), i), and masks 0, 1, 8, 9 form a
    # Q-basis of it. Expanding entries in this basis preserves rational linear
    # relations, so the rank of the coordinate rows is the Q-rank of the projectors.
    seed_real_rows: list[list[Fraction]] = []
    for _, _, z in seeds:
        row: list[Fraction] = []
        for a in range(3):
            for b in range(3):
                val = z[a] * z[b].conj()
                # Take the 4 Q-coordinates in {1, sqrt(3), i, i*sqrt(3)}:
                # one row per seed projector. The exact Q-rank of all six rows
                # is checked below; the integer eigenbasis of the Gram matrix
                # then checks the real rank 5 separately.
                row.append(val.c[0])
                row.append(val.c[1])
                row.append(val.c[8])
                row.append(val.c[9])
        seed_real_rows.append(row)
    # Also exact identity sum_j Y_{0,j} == sum_j Y_{1,j} == 3 I_3
    for t in range(2):
        for a in range(3):
            for b in range(3):
                tot = a0
                for j in range(3):
                    z = seeds[3 * t + j][2]
                    tot = tot + z[a] * z[b].conj()
                target = Alg16.rat(3) if a == b else a0
                em.check(f'seed_sum_id_{t}_{a}_{b}', tot == target)
    em.check('seed_q_rank_5', rational_rank(seed_real_rows) == 5,
             'Exact Q-linear rank of the 6 seed projectors is 5')

    # Exact integer eigenbasis verification of the 6 x 6 seed projector Gram matrix
    # G_seed[p, q] = |<z_p, z_q>|^2 = 9*I_3 on diagonal blocks and 3*J_3 off-diagonal.
    g_seed = [[0] * 6 for _ in range(6)]
    for p in range(6):
        zp = seeds[p][2]
        for q in range(6):
            zq = seeds[q][2]
            ip = a0
            for ell in range(3):
                ip = ip + zp[ell] * zq[ell].conj()
            ns = ip.norm_sq()
            em.check(f'seed_gram_rat_{p}_{q}',
                     all(ns.c[m_idx] == 0 for m_idx in range(1, 16))
                     and ns.c[0].denominator == 1)
            g_seed[p][q] = int(ns.c[0].numerator)
    seed_eigvecs = [
        ([1, 1, 1, 1, 1, 1], 18),
        ([1, -1, 0, 0, 0, 0], 9),
        ([1, 1, -2, 0, 0, 0], 9),
        ([0, 0, 0, 1, -1, 0], 9),
        ([0, 0, 0, 1, 1, -2], 9),
        ([1, 1, 1, -1, -1, -1], 0),
    ]
    for eidx, (vec, eigval) in enumerate(seed_eigvecs):
        gv = [sum(g_seed[p][q] * vec[q] for q in range(6)) for p in range(6)]
        em.check(f'seed_gram_eig_{eidx}',
                 gv == [eigval * x for x in vec],
                 f'eig={eigval}')
    # Check pairwise orthogonality of the 6 eigenvectors
    for p in range(6):
        for q in range(p + 1, 6):
            dot = sum(seed_eigvecs[p][0][k] * seed_eigvecs[q][0][k] for k in range(6))
            em.check(f'seed_gram_orth_{p}_{q}', dot == 0)

    # -----------------------------------------------------------------------
    # Part 2: Exact r = 4 (m = 1, t_0 = 1/2) witness verification in Alg16
    # -----------------------------------------------------------------------
    t0_q = Fraction(1, 2)
    rad_a = s39.scale(Fraction(1, 6))  # sqrt(39)/6 = sqrt(13/12) when z_1 != 1
    rad_b = s7.scale(Fraction(1, 6))   # sqrt(7)/6  = sqrt(7/36)  when z_1 == 1
    em.check('r4_rad_a_sq', rad_a * rad_a == Alg16.rat(Fraction(13, 12)))
    em.check('r4_rad_b_sq', rad_b * rad_b == Alg16.rat(Fraction(7, 36)))
    em.check('r4_rho_rad_ratio', rho_a * rad_b == rad_a)

    r4_v: list[list[Alg16]] = []
    r4_x: list[list[Alg16]] = []
    r4_entries_checked = 0
    for idx_s, (t, j, z) in enumerate(seeds):
        L = a1 + z[1].scale(t0_q)
        is_z1_one = ((t + 1 + j) % 3 == 0)
        ns_expected = Alg16.rat(Fraction(9, 4) if is_z1_one else Fraction(3, 4))
        em.check(f'r4_L_normsq_{idx_s}', L.norm_sq() == ns_expected)
        rad = rad_b if is_z1_one else rad_a
        d = ii * L * rad
        for eps in (1, -1):
            y = (-L).scale(Fraction(1, 2)) + (d if eps == 1 else -d)
            v = [z[0], z[1], z[2], y]
            # x = T_4 v = (z_0, z_1, z_2, y, (F_3^* z)_0, (F_3^* z)_1, (F_3^* z)_2, y + L)
            fz = []
            for k in range(3):
                fkz = a0
                for ell in range(3):
                    fkz = fkz + omega_pows[(-k * ell) % 3] * z[ell]
                fz.append(fkz * inv_s3)
            x = [z[0], z[1], z[2], y, fz[0], fz[1], fz[2], y + L]
            for mu, xmu in enumerate(x):
                em.check(f'r4_x_norm_{idx_s}_{eps}_{mu}', xmu.norm_sq() == a1)
                r4_entries_checked += 1
            r4_v.append(v)
            r4_x.append(x)

    em.check('r4_atom_count', len(r4_x) == 12 and r4_entries_checked == 96)
    em.emit('r4AtomEntriesCount', r4_entries_checked,
            note='Total entries of the 12 lifted r = 4 atom vectors (12 x 8 = 96)')

    # Exact nullspace vectors c_even, c_odd (matching Main.lean lines 583-592)
    u_int = [1 if k < 6 else -1 for k in range(12)]
    special = {4, 5, 8, 9}
    a_int = [
        0 if k in special else (1 if k < 6 else -1) * (1 if k % 2 == 0 else -1)
        for k in range(12)
    ]
    b_int = [
        (1 if k < 6 else -1) * (1 if k % 2 == 0 else -1) if k in special else 0
        for k in range(12)
    ]
    c_even_a = [Alg16.rat(u_int[k]) for k in range(12)]
    c_odd_a = [Alg16.rat(a_int[k]) + rho_a.scale(b_int[k]) for k in range(12)]

    for name, vec in (('even', c_even_a), ('odd', c_odd_a)):
        for p in range(4):
            for q in range(4):
                tot = a0
                for k in range(12):
                    tot = tot + vec[k] * r4_v[k][p] * r4_v[k][q].conj()
                em.check(f'r4_ker_{name}_{p}_{q}', tot.is_zero())

    # Exact non-concurrency check over all C(12, 3) = 220 unordered triples
    w_int = [k + 1 for k in range(12)]
    w_denom = sum(w_int)
    em.check('r4_w_sum', w_denom == 78)
    em.emit('r4WitnessDenom', w_denom, note='Sum 1 + 2 + ... + 12 = 78')

    def _row_eq(i: int, j: int) -> bool:
        return (u_int[i], a_int[i], b_int[i]) == (u_int[j], a_int[j], b_int[j])

    def _row_neg(i: int, j: int) -> bool:
        return (u_int[i], a_int[i], b_int[i]) == (-u_int[j], -a_int[j], -b_int[j])

    triples_total = 0
    triples_parallel_pair = 0
    triples_det_nonzero = 0
    triples_concurrent = 0
    for i, j, k in itertools.combinations(range(12), 3):
        triples_total += 1
        if (_row_eq(i, j) or _row_eq(i, k) or _row_eq(j, k)
                or _row_neg(i, j) or _row_neg(i, k) or _row_neg(j, k)):
            triples_parallel_pair += 1
            continue
        det_a = (
            w_int[i] * (u_int[j] * a_int[k] - u_int[k] * a_int[j])
            - w_int[j] * (u_int[i] * a_int[k] - u_int[k] * a_int[i])
            + w_int[k] * (u_int[i] * a_int[j] - u_int[j] * a_int[i])
        )
        det_b = (
            w_int[i] * (u_int[j] * b_int[k] - u_int[k] * b_int[j])
            - w_int[j] * (u_int[i] * b_int[k] - u_int[k] * b_int[i])
            + w_int[k] * (u_int[i] * b_int[j] - u_int[j] * b_int[i])
        )
        if det_a != 0 or det_b != 0:
            triples_det_nonzero += 1
        else:
            triples_concurrent += 1

    em.check(
        'r4_no_concurrent_triples',
        triples_total == 220 and triples_concurrent == 0
        and triples_parallel_pair + triples_det_nonzero == 220,
        f'total={triples_total}, parallel={triples_parallel_pair}, det_nz={triples_det_nonzero}',
    )
    em.emit('r4TriplesCount', triples_total, note='Unordered triples C(12, 3) = 220 at r = 4')
    em.emit('r4TriplesParallel', triples_parallel_pair,
            note='Triples at r = 4 containing a parallel row pair (ratio +-1)')
    em.emit('r4TriplesDetNonzero', triples_det_nonzero,
            note='Non-parallel triples at r = 4 with (det_A, det_B) != (0, 0)')

    # Also verify exact number of feasible vertices in Q(sqrt(273)) for w* and w_unif
    rho_q = QuadReal(0, Fraction(1, 7))  # sqrt(273)/7 = sqrt(39/7)
    u_q = [QuadReal(x) for x in u_int]
    v_q = [QuadReal(a_int[k]) + QuadReal(b_int[k]) * rho_q for k in range(12)]
    w_q = [QuadReal(x) for x in w_int]  # scaled by 78

    def _enumerate_vertices(weights_q: list[QuadReal]) -> list[tuple[QuadReal, QuadReal, tuple[int, ...]]]:
        verts: list[tuple[QuadReal, QuadReal, tuple[int, ...]]] = []
        seen: set[tuple[Fraction, Fraction, Fraction, Fraction]] = set()
        for i, j in itertools.combinations(range(12), 2):
            det = u_q[i] * v_q[j] - u_q[j] * v_q[i]
            if det.sign() == 0:
                continue
            # Solve u_i * X + v_i * Y = -w_i, u_j * X + v_j * Y = -w_j
            xv = (-weights_q[i] * v_q[j] + weights_q[j] * v_q[i]) / det
            yv = (-u_q[i] * weights_q[j] + u_q[j] * weights_q[i]) / det
            key = (xv.a, xv.b, yv.a, yv.b)
            if key in seen:
                continue
            ok = True
            zeros = []
            for k in range(12):
                val = weights_q[k] + u_q[k] * xv + v_q[k] * yv
                sg = val.sign()
                if sg < 0:
                    ok = False
                    break
                if sg == 0:
                    zeros.append(k)
            if ok:
                seen.add(key)
                verts.append((xv, yv, tuple(zeros)))
        return verts

    wstar_verts = _enumerate_vertices(w_q)
    wstar_min_supp = min(12 - len(zs) for _, _, zs in wstar_verts)
    wstar_max_supp = max(12 - len(zs) for _, _, zs in wstar_verts)
    em.check(
        'r4_wstar_polygon_exact',
        len(wstar_verts) == 8 and wstar_min_supp == 10 and wstar_max_supp == 10,
        f'vertices={len(wstar_verts)}, supports=[{wstar_min_supp}, {wstar_max_supp}]',
    )
    em.emit('r4PolygonVertices', len(wstar_verts),
            note='Exact number of feasible vertices of the r = 4 witness weight polygon')

    # Pick a clean vertex: (0, 1) has u=(1,1), v=(1,-1), w=(1,2) -> X=-3/2, Y=1/2?
    # Sort vertices by zero pair to choose the cleanest purely rational one if any
    wstar_verts.sort(key=lambda item: item[2])
    rational_verts = [vt for vt in wstar_verts if vt[0].b == 0 and vt[1].b == 0]
    em.check('r4_has_rational_vertex', len(rational_verts) == 2,
             f'rational vertices={[(v[0].a, v[1].a, v[2]) for v in rational_verts]}')
    v_pick = rational_verts[0]
    xv_p, yv_p, zpair_p = v_pick
    # Check exact weights at both rational vertices:
    c_pick = [w_q[k] + u_q[k] * xv_p + v_q[k] * yv_p for k in range(12)]
    em.check('r4_pick_sum_78', sum((x for x in c_pick), QuadReal(0)) == QuadReal(78))
    xv_p2, yv_p2, zpair_p2 = rational_verts[1]
    c_pick2 = [w_q[k] + u_q[k] * xv_p2 + v_q[k] * yv_p2 for k in range(12)]
    em.check('r4_second_rat_vertex_ok',
             sum((x for x in c_pick2), QuadReal(0)) == QuadReal(78)
             and zpair_p2 == (6, 7)
             and xv_p2.a == Fraction(15, 2)
             and yv_p2.a == Fraction(-1, 2)
             and sum(1 for x in c_pick2 if x.sign() > 0) == 10,
             f'v2=({xv_p2.a}, {yv_p2.a}), zeros={zpair_p2}')
    em.emit('r4RatVertCount', len(rational_verts),
            note='Feasible vertices of the r = 4 witness polygon with rational (X, Y)')

    # Verify active facets vs strictly redundant half-planes at all 8 octagon vertices
    active_atoms = sorted({idx for _, _, zs in wstar_verts for idx in zs})
    redundant_atoms = [k for k in range(12) if k not in active_atoms]
    em.check('r4_active_facets_exact',
             active_atoms == [0, 1, 4, 5, 6, 7, 8, 9]
             and redundant_atoms == [2, 3, 10, 11],
             f'active={active_atoms}, redundant={redundant_atoms}')

    def _fmt_frac_tex(f: Fraction, signed: bool = False) -> str:
        if f.denominator == 1:
            n = f.numerator
            if signed:
                return f'+ {n}' if n > 0 else f'- {-n}'
            return str(n)
        n = abs(f.numerator)
        d = f.denominator
        core = f'\\tfrac{{{n}}}{{{d}}}'
        if signed:
            return f'+ {core}' if f.numerator > 0 else f'- {core}'
        return f'-{core}' if f.numerator < 0 else core

    def _fmt_qrho_tex(q: QuadReal) -> str:
        a = q.a
        br = q.b * 7  # coefficient of rho = sqrt(273)/7
        if br == 0:
            return _fmt_frac_tex(a, signed=False)
        if a == 0:
            if br == 1:
                return '\\rho'
            if br == -1:
                return '-\\rho'
            return f'{_fmt_frac_tex(br, signed=False)}\\rho'
        if br == 1:
            r_part = '+ \\rho'
        elif br == -1:
            r_part = '- \\rho'
        else:
            r_part = f'{_fmt_frac_tex(br, signed=True)}\\rho'
        return f'{_fmt_frac_tex(a, signed=False)} {r_part}'

    # Order the 8 vertices counterclockwise around the centroid, starting at (0, 1)
    s273 = math.sqrt(273.0)
    cx_v = sum(float(v[0].a) + float(v[0].b) * s273 for v in wstar_verts) / len(wstar_verts)
    cy_v = sum(float(v[1].a) + float(v[1].b) * s273 for v in wstar_verts) / len(wstar_verts)
    ccw_verts = sorted(
        wstar_verts,
        key=lambda v: math.atan2(
            (float(v[1].a) + float(v[1].b) * s273) - cy_v,
            (float(v[0].a) + float(v[0].b) * s273) - cx_v,
        ),
    )
    start_idx = next(idx for idx, vt in enumerate(ccw_verts) if vt[2] == (0, 1))
    ccw_verts = ccw_verts[start_idx:] + ccw_verts[:start_idx]
    r4_vertex_rows: list[str] = []
    for vnum, (xv, yv, zs) in enumerate(ccw_verts, 1):
        field_tag = '$\\mathbb{Q}$' if (xv.b == 0 and yv.b == 0) else '$\\mathbb{Q}(\\rho)$'
        row_end = '\\\\[2pt]' if vnum < len(ccw_verts) else '\\\\'
        r4_vertex_rows.append(
            f'$V_{vnum}$ & $\\{{{zs[0]}, {zs[1]}\\}}$ & ${_fmt_qrho_tex(xv)}$ & '
            f'${_fmt_qrho_tex(yv)}$ & ${12 - len(zs)}$ & {field_tag} {row_end}'
        )
    em.emit_table('r4VertexRows', '\n'.join(r4_vertex_rows))

    # Compare against uniform weights w_unif = (1, ..., 1) (scaled by 12)
    unif_verts = _enumerate_vertices([QuadReal(1)] * 12)
    unif_min_supp = min(12 - len(zs) for _, _, zs in unif_verts)
    em.check('r4_uniform_fails', unif_min_supp < 10 and unif_min_supp == 6,
             f'uniform vertices={len(unif_verts)}, min_supp={unif_min_supp}')
    em.emit('r4UnifVertices', len(unif_verts),
            note='Feasible vertices of the uniform r = 4 weight polygon')
    em.emit('r4UnifMinSupp', unif_min_supp,
            note='Minimum toroidal decomposition length for uniform weights at r = 4')

    # Emit r = 4 nullspace table rows (12 rows)
    r4_table_rows: list[str] = []
    for k in range(12):
        t = k // 6
        j = (k % 6) // 2
        eps_s = '+' if k % 2 == 0 else '-'
        z1_exp = (t + 1 + j) % 3
        z1_tex = '1' if z1_exp == 0 else ('\\omega' if z1_exp == 1 else '\\omega^2')
        lsq_tex = '9/4' if z1_exp == 0 else '3/4'
        rad_tex = '\\sqrt{7}/6' if z1_exp == 0 else '\\sqrt{13/12}'
        ue_tex = '+1' if u_int[k] == 1 else '-1'
        if b_int[k] == 0:
            uo_tex = '+1' if a_int[k] == 1 else '-1'
        else:
            uo_tex = '+\\rho' if b_int[k] == 1 else '-\\rho'
        r4_table_rows.append(
            f'${k}$ & $({t + 1}, {j}, {eps_s})$ & ${z1_tex}$ & ${lsq_tex}$ & '
            f'${rad_tex}$ & ${k + 1}/78$ & ${ue_tex}$ & ${uo_tex}$ \\\\'
        )
    em.emit_table('r4NullspaceRows', '\n'.join(r4_table_rows))

    # Emit the cleanest purely rational 10-atom vertex info (scaled by 1/78)
    em.emit('r4VertShiftX', str(xv_p.a), tex=xv_p.fmt_tex(),
            note='Scaled nullspace shift 78*c_1 of rational r = 4 vertex')
    em.emit('r4VertShiftY', str(yv_p.a), tex=yv_p.fmt_tex(),
            note='Scaled nullspace shift 78*c_2 of rational r = 4 vertex')
    # Also check how many vertices are exact and count zero-pairs
    # -----------------------------------------------------------------------
    # Part 3: Scaling table and numerical cross-checks for r = 3..10
    # -----------------------------------------------------------------------
    w_c = cmath.exp(2j * math.pi / 3.0)
    ranks_checked = list(range(3, 11))
    scaling_rows: list[str] = []
    by_rank: dict[int, tuple[int, int, int]] = {}
    max_mod_err_all = 0.0
    max_cov_rem_all = 0.0
    min_cov_piv_all = float('inf')
    min_atom_sep_all = float('inf')

    def _is_prime_power(n: int) -> bool:
        if n < 2:
            return False
        d = 2
        while d * d <= n:
            if n % d == 0:
                while n % d == 0:
                    n //= d
                return n == 1
            d += 1
        return True

    for r in ranks_checked:
        m = r - 3
        n = 2 * r
        n_atoms = 6 * (1 << m)
        dim_l1 = 5
        dim_l2 = 5 * m
        dim_l3 = m * (m - 1)
        dim_h = (r - 1) ** 2 + 1
        em.check(f'layer_sum_r{r}', dim_l1 + dim_l2 + dim_l3 == dim_h)
        opsys = 2 * r - 1
        he_ub = r * r - r
        gap = r - 2

        t_params = [(k + 1) / (r - 2) for k in range(m)]
        # Build all 6 * 2^m atom preimages v in C^r and x in C^{2r}
        seeds_c = []
        for t in range(2):
            for j in range(3):
                zc = [w_c ** (((t + 1) * ell * ell + j * ell) % 3) for ell in range(3)]
                fzc = [
                    sum(w_c ** ((-k * ell) % 3) * zc[ell] for ell in range(3)) / math.sqrt(3.0)
                    for k in range(3)
                ]
                Ls = [1.0 + tk * zc[1] for tk in t_params]
                ds = [1j * L * math.sqrt(1.0 / (L.real * L.real + L.imag * L.imag) - 0.25) for L in Ls]
                seeds_c.append((zc, fzc, Ls, ds))

        # Accumulate r^2 x r^2 real Hermitian covariance matrix C = sum_s vec(v v^*) vec(v v^*)^T
        # using orthonormal real basis of Herm_r: diagonal (r entries), sqrt(2)*Re (off-diag),
        # sqrt(2)*Im (off-diag).
        dim_herm = r * r
        cov = [[0.0] * dim_herm for _ in range(dim_herm)]
        B = [[0j] * n for _ in range(n)]
        denom = n_atoms * (n_atoms + 1) // 2
        sq2 = math.sqrt(2.0)
        atom_idx = 0
        rank_atoms_x: list[list[complex]] = []
        for zc, fzc, Ls, ds in seeds_c:
            for bits in range(1 << m):
                ys = [
                    -0.5 * Ls[k] + (ds[k] if ((bits >> k) & 1) == 0 else -ds[k])
                    for k in range(m)
                ]
                v = zc + ys
                x = zc + ys + fzc + [ys[k] + Ls[k] for k in range(m)]
                rank_atoms_x.append(x)
                for xmu in x:
                    err = abs(abs(xmu) - 1.0)
                    if err > max_mod_err_all:
                        max_mod_err_all = err
                # Real coordinates of v v^*
                rc = [0.0] * dim_herm
                pos = 0
                for a in range(r):
                    va = v[a]
                    rc[pos] = va.real * va.real + va.imag * va.imag
                    pos += 1
                    for b in range(a + 1, r):
                        prod = va * v[b].conjugate()
                        rc[pos] = sq2 * prod.real
                        rc[pos + 1] = sq2 * prod.imag
                        pos += 2
                for p in range(dim_herm):
                    rp = rc[p]
                    crow = cov[p]
                    for q in range(p, dim_herm):
                        crow[q] += rp * rc[q]
                # Weighted sum B = sum_s ((idx + 1) / denom) x x^*
                wt = (atom_idx + 1) / denom
                for p in range(n):
                    wxp = wt * x[p]
                    brow = B[p]
                    for q in range(p, n):
                        brow[q] += wxp * x[q].conjugate()
                atom_idx += 1

        for p in range(dim_herm):
            for q in range(p):
                cov[p][q] = cov[q][p]
        for p in range(n):
            for q in range(p):
                B[p][q] = B[q][p].conjugate()

        cov_rk, cov_piv, cov_rem = pivoted_cholesky_rank(cov, 1e-8)
        em.check(f'cov_rank_r{r}', cov_rk == dim_h,
                 f'r={r}: rk={cov_rk}, expected={dim_h}, piv={cov_piv:.3e}, remainder below 1e-8')
        min_cov_piv_all = min(min_cov_piv_all, cov_piv)
        max_cov_rem_all = max(max_cov_rem_all, cov_rem)

        b_rk, b_piv, b_rem = hermitian_cholesky_rank(B, 1e-8)
        BB = [[B[p][q] * B[p][q].conjugate() for q in range(n)] for p in range(n)]
        bb_rk, bb_piv, bb_rem = hermitian_cholesky_rank(BB, 1e-8)
        em.check(f'b_ranks_r{r}', b_rk == r and bb_rk == opsys,
                 f'r={r}: rankB={b_rk} (piv={b_piv:.2e}, remainder below 1e-8), rankBB={bb_rk}')

        # Pairwise Frobenius separation ||E_a - E_b||_F = sqrt(2 n^2 - 2 |<x_a, x_b>|^2)
        min_sep_sq_r = float('inf')
        for pa in range(n_atoms):
            xa = rank_atoms_x[pa]
            for pb in range(pa + 1, n_atoms):
                xb = rank_atoms_x[pb]
                ip = sum(xa[q].conjugate() * xb[q] for q in range(n))
                d2 = 2.0 * n * n - 2.0 * (ip.real * ip.real + ip.imag * ip.imag)
                if d2 < min_sep_sq_r:
                    min_sep_sq_r = d2
        min_sep_r = math.sqrt(max(0.0, min_sep_sq_r))
        em.check(f'atom_sep_r{r}', min_sep_r > 6.0,
                 f'r={r}: min ||E_a - E_b||_F = {min_sep_r:.6f}')
        min_atom_sep_all = min(min_atom_sep_all, min_sep_r)

        # At r = 5 (24 atoms, span 17), check uniform-weight collapse via the even
        # t = 0 minus t = 1 nullspace vector (drops half the atoms -> support 12 < 17).
        if r == 5:
            half = n_atoms // 2
            max_even_err = 0.0
            for p in range(n):
                for q in range(n):
                    s_diff = sum(
                        (1.0 if a < half else -1.0)
                        * rank_atoms_x[a][p]
                        * rank_atoms_x[a][q].conjugate()
                        for a in range(n_atoms)
                    )
                    if abs(s_diff) > max_even_err:
                        max_even_err = abs(s_diff)
            em.check('r5_even_null_collapse',
                     max_even_err < 1e-12 and (n_atoms - dim_h) == 7 and half == 12,
                     f'max_even_err={max_even_err:.3e}, null_dim={n_atoms - dim_h}, half={half}')
            em.emit('r5NullDim', n_atoms - dim_h,
                    note='Nullspace dimension 24 - 17 = 7 of the lifted atoms at r = 5')
            em.emit('r5UnifCollSupp', half,
                    note='Upper bound on uniform-weight toroidal length at r = 5 via even nullspace drop')

        # Table formatting
        d_mub = r - 1
        ex17_str = f'${2 * r - 2}$' if _is_prime_power(d_mub) else '--'
        # Parity/primality tag
        kind_str = 'prime' if r in (3, 5, 7) else 'comp.'
        by_rank[r] = (n_atoms, dim_h, he_ub)
        scaling_rows.append(
            f'${r}$ & {kind_str} & ${m}$ & ${n}$ & ${format_tex_int(n_atoms)}$ & '
            f'${dim_l1}+{dim_l2}+{dim_l3}={dim_h}$ & ${opsys}$ & {ex17_str} & '
            f'${he_ub}$ & ${gap}$ \\\\'
        )

    em.check('mod_err_all', max_mod_err_all < 1e-12, f'max_mod_err={max_mod_err_all:.3e}')
    em.check('cov_gap_all', min_cov_piv_all > 0.35 and max_cov_rem_all < 1e-11,
             f'min_piv={min_cov_piv_all:.4f}, max_rem below 1e-11')
    em.emit_table('scalingRows', '\n'.join(scaling_rows))
    em.emit('ranksCheckedCount', len(ranks_checked),
            note='Number of consecutive integer Choi ranks r = 3..10 checked')
    em.emit('r10AtomsCount', by_rank[10][0], note='6 * 2^7 lifted atoms at r = 10')
    for _r in (3, 4, 5, 6, 8, 9, 10):
        em.emit(f'r{_r}QuadLb', by_rank[_r][1], note=f'(r - 1)^2 + 1 at r = {_r}')
        em.emit(f'r{_r}HeUb', by_rank[_r][2], note=f'r^2 - r at r = {_r}')
    # Outward-safe ceiling on the observed maximum unimodularity error
    if max_mod_err_all > 0.0:
        _exp = math.floor(math.log10(max_mod_err_all))
        _mant_ceil = math.ceil((max_mod_err_all / (10.0 ** _exp)) * 100.0) / 100.0
        _ceil_val = _mant_ceil * (10.0 ** _exp)
        em.check('mod_err_ceil_safe', max_mod_err_all <= _ceil_val)
        _ceil_tex = f'{_mant_ceil:.2f} \\times 10^{{{_exp}}}'
    else:
        _ceil_val = 0.0
        _ceil_tex = '0'
    em.emit('maxModErrCeil', _ceil_val, tex=_ceil_tex,
            note='Outward-safe upper bound on observed max | |x_mu| - 1 | across r = 3..10')
    # Rounded-down lower bound on pairwise Frobenius separation across all r = 3..10
    _sep_floor = math.floor(min_atom_sep_all * 100.0) / 100.0
    em.check('atom_sep_floor_safe', _sep_floor <= min_atom_sep_all and _sep_floor >= 6.0,
             f'min_sep={min_atom_sep_all:.6f}, floor={_sep_floor:.2f}')
    em.emit('minAtomSepFloor', _sep_floor, tex=f'{_sep_floor:.2f}',
            note='Rounded-down lower bound on min_{a < b} ||E_a - E_b||_F across r = 3..10')

    # Verify the instant witness Python snippet (r = 4) verbatim
    _instant_witness_check()
    em.check('instant_witness_snippet_ok', True)
    em.emit('totalChecksCount', len(em.checks),
            note='Total exact and numerical assertions verified in compute.py')

    em.save()


def _instant_witness_check() -> None:
    import cmath, math
    w = cmath.exp(2j * math.pi / 3)
    zs = [[w**((t*l*l + j*l) % 3) for l in range(3)]
          for t in (1, 2) for j in range(3)]
    X = []
    for z in zs:
        L = 1 + 0.5 * z[1]
        d = 1j * L * math.sqrt(1 / abs(L)**2 - 0.25)
        fz = [sum(w**((-k*l) % 3) * z[l] for l in range(3))
              / 3**0.5 for k in range(3)]
        for e in (1, -1):
            y = -L / 2 + e * d
            X.append(z + [y] + fz + [y + L])
    rho = math.sqrt(39 / 7)
    u = [1]*6 + [-1]*6
    v = [1, -1, 1, -1, rho, -rho, -1, 1, -rho, rho, -1, 1]
    assert all(abs(abs(c) - 1) < 1e-12 for x in X for c in x)
    for c in (u, v):
        assert all(abs(sum(c[k]*X[k][p]*X[k][q].conjugate()
            for k in range(12))) < 1e-12
            for p in range(8) for q in range(8))


if __name__ == '__main__':
    main()
