"""Hermetic exact computation script for balanced-slice quadratic kurtosis."""

# Standard Library
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

# First Party
from ouropen_emit import Emitter


def slice_v(n: int, j: int) -> Fraction:
    """Exact slice moment factor V_j = 4^j C(n - 2j, n/2 - j) / C(n, n/2)."""
    m = n // 2
    return Fraction(4**j * comb(n - 2 * j, m - j), comb(n, m))


def weights(n: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Positive combination weights (alpha, beta, gamma, delta) for n >= 8."""
    u = n - 8
    d = n - 6
    alpha = Fraction(
        2 * (u**3 + 31 * u**2 + 270 * u + 708),
        3 * n * d * (n - 1),
    )
    beta = Fraction(
        4 * (u**3 + 10 * u**2 + 24 * u + 24),
        3 * n * d * (n - 4),
    )
    gamma = Fraction(
        3 * u**3 + 40 * u**2 + 148 * u + 120,
        n * d * (n - 4),
    )
    poly = (
        2 * u**5 + 55 * u**4 + 587 * u**3 + 2966 * u**2 + 6740 * u + 4776
    )
    delta = Fraction(2 * poly, n * d * (n - 4) * (n - 3) * (n - 1))
    return alpha, beta, gamma, delta


def spectral_factor(size: int) -> Fraction:
    """Exact spectral coefficient (N^2 - 3N + 3) / (N(N - 1))."""
    return Fraction(size**2 - 3 * size + 3, size * (size - 1))


def const_c(n: int) -> Fraction:
    """Master identity constant C_n from Section 5."""
    alpha, _, gamma, delta = weights(n)
    return (
        Fraction(3, 4)
        - 3 * alpha / ((n - 4) * (n - 3) * (n - 2))
        + gamma * spectral_factor(n - 1)
        - delta / n
    )


def extremal_moments(m: int) -> tuple[Fraction, Fraction, Fraction]:
    """Exact (M_2, M_4, M_4 / M_2^2) from the binomial sum in Theorem 2."""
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
    return m2, m4, m4 / (m2 * m2)


def closed_form_kurtosis(m: int) -> Fraction:
    """Rational closed form for K_max(m) = M_4(m) / M_2(m)^2 (m >= 4)."""
    num = (2 * m - 3) * (
        30 * m**5 - 213 * m**4 + 493 * m**3 - 438 * m**2 + 156 * m - 20
    )
    den = m**3 * (m - 1) * (2 * m - 7) * (2 * m - 5)
    return Fraction(num, den)


def closed_form_m2(m: int) -> Fraction:
    """Rational closed form for M_2(m) = 4 m^3 (m-1)^2 / ((2m-3)(2m-1)^2)."""
    return Fraction(4 * m**3 * (m - 1)**2, (2 * m - 3) * (2 * m - 1)**2)


def block_kurtosis(m: int, length: int) -> Fraction:
    """Exact kurtosis of centered squared sum over a subset of given size."""
    n = 2 * m
    total_cnt = 0
    mean_sum = Fraction(0)
    s2 = Fraction(0)
    s4 = Fraction(0)
    for k in range(length + 1):
        cnt = comb(length, k) * comb(n - length, m - k)
        if cnt == 0:
            continue
        val = Fraction((2 * k - length)**2) - Fraction(
            length * (n - length), n - 1
        )
        total_cnt += cnt
        mean_sum += cnt * val
        s2 += cnt * val**2
        s4 += cnt * val**4
    assert total_cnt == comb(n, m) and mean_sum == 0 and s2 > 0
    return (s4 / total_cnt) / (s2 / total_cnt)**2


def row_center(raw: list[list[int]]) -> list[list[Fraction]]:
    """Apply Section 2 row-sum removal to symmetric zero-diagonal matrix."""
    n = len(raw)
    l_row = [Fraction(sum(raw[i])) for i in range(n)]
    big_l = sum(l_row) / (2 * (n - 1))
    u = [-(l_row[i] - big_l) / (n - 2) for i in range(n)]
    assert sum(u) == -big_l
    out = [
        [
            Fraction(raw[i][j]) + u[i] + u[j] if i != j else Fraction(0)
            for j in range(n)
        ]
        for i in range(n)
    ]
    assert all(sum(row) == 0 for row in out)
    return out


def slice_audit_matrix(
    raw: list[list[int]],
) -> tuple[Fraction, tuple[Fraction, Fraction, Fraction, Fraction]]:
    """Compute exact kurtosis and normalized error channels on Omega_m."""
    n = len(raw)
    m = n // 2
    a = row_center(raw)
    edges = list(combinations(range(n), 2))
    vals = []
    for pos in combinations(range(n), m):
        x = [1 if i in pos else -1 for i in range(n)]
        q_orig = sum(
            raw[i][j] * (x[i] * x[j] + Fraction(1, n - 1)) for i, j in edges
        )
        q_adj = sum(a[i][j] * x[i] * x[j] for i, j in edges)
        assert q_orig == q_adj
        vals.append(q_adj)
    cnt = len(vals)
    assert cnt == comb(n, m) and sum(vals) == 0
    e2 = sum(v * v for v in vals) / cnt
    e4 = sum(v**4 for v in vals) / cnt
    assert e2 > 0
    kurt = e4 / (e2 * e2)

    b = [[sum(a[i][k] * a[k][j] for k in range(n)) for j in range(n)]
         for i in range(n)]
    r = [b[i][i] for i in range(n)]
    s = sum(r)
    big_r = sum(ri * ri for ri in r)
    big_u = sum(b[i][j]**2 for i in range(n) for j in range(n))
    big_f = sum(a[i][j]**4 for i in range(n) for j in range(n))
    big_t = sum(a[i][j]**2 * b[i][j] for i in range(n) for j in range(n))

    v2 = slice_v(n, 2)
    v4 = slice_v(n, 4)
    assert e2 == v2 * s / 2

    d_mat = {(i, j): b[i][j] - 2 * a[i][j]**2
             for i, j in permutations(range(n), 2)}
    g_mat = {(i, j): -b[i][j] - a[i][j]**2
             for i, j in permutations(range(n), 2)}
    e_h_def = Fraction(0)
    e_w_def = Fraction(0)
    for i, j, k in permutations(range(n), 3):
        big_h = a[i][j] * a[i][k] + a[i][j] * a[j][k] + a[i][k] * a[j][k]
        h_ijk = (
            (d_mat[i, j] + d_mat[i, k] + d_mat[j, k]) / (n - 4)
            + 3 * (r[i] + r[j] + r[k]) / ((n - 4) * (n - 3))
            - 3 * s / ((n - 4) * (n - 3) * (n - 2))
        )
        big_w = a[i][j] * (a[i][k] - a[j][k])
        w_ijk = (g_mat[i, k] - g_mat[j, k]) / (n - 1)
        e_h_def += (big_h - h_ijk)**2
        e_w_def += (big_w - w_ijk)**2
    e_h = e_h_def / 3
    e_w = e_w_def / 2

    e_h_id = (
        big_r - big_f + 2 * big_t
        - (big_u - big_r - 4 * big_t + 4 * big_f) / (n - 4)
        + 9 * big_r / ((n - 4) * (n - 3))
        - 3 * s * s / ((n - 4) * (n - 3) * (n - 2))
    )
    e_w_id = (
        big_r - big_f - big_t
        - (big_u - big_r + 2 * big_t + big_f) / (n - 1)
    )
    assert e_h == e_h_id and e_w == e_w_id

    e_z = spectral_factor(n - 1) * s * s - big_u
    err_j = big_r - s * s / n
    assert min(e_h, e_w, e_z, err_j) >= 0

    alpha, beta, gamma, delta = weights(n)
    lhs = e4 / v4 + alpha * e_h + beta * e_w + gamma * e_z + delta * err_j
    assert lhs == const_c(n) * s * s

    scale = 4 * v4 / (v2 * v2 * s * s)
    channels = (
        scale * alpha * e_h,
        scale * beta * e_w,
        scale * gamma * e_z,
        scale * delta * err_j,
    )
    _, _, kmax = extremal_moments(m)
    assert kurt + sum(channels) == kmax
    return kurt, channels


def block_raw(n: int, length: int) -> list[list[int]]:
    """Zero-diagonal symmetric indicator matrix on pairs inside [length]."""
    return [
        [1 if (i != j and i < length and j < length) else 0 for j in range(n)]
        for i in range(n)
    ]


def fmt_frac(fr: Fraction) -> str:
    """Format an exact Fraction as a LaTeX inline fraction p/q or integer."""
    if fr.denominator == 1:
        return str(fr.numerator)
    return f'{fr.numerator}/{fr.denominator}'


def main() -> None:
    e = Emitter()

    # 1. Exact symbolic cancellation and bound identification for m = 4..40.
    checked_ms = list(range(4, 41))
    cancel_ok = True
    closed_ok = True
    for m in checked_ms:
        n = 2 * m
        d = n - 6
        alpha, beta, gamma, delta = weights(n)
        x = alpha / (n - 4)
        y = beta / (n - 1)
        ok_n = (
            min(alpha, beta, gamma, delta) > 0
            and n * (x + y) == 2 + Fraction(8 * (d + 5), d * (d + 2))
            and 2 * (n - 2) * x - (n + 1) * y == Fraction(24, d)
            and gamma + x + y == 3
            and delta + (n - 3 + Fraction(9, n - 3)) * x + n * y
            == 6 + Fraction(12, d)
        )
        cancel_ok = cancel_ok and ok_n
        m2, m4, kmax = extremal_moments(m)
        v2 = slice_v(n, 2)
        v4 = slice_v(n, 4)
        ok_m = (
            4 * v4 * const_c(n) / (v2 * v2) == kmax
            and m2 == closed_form_m2(m)
            and kmax == closed_form_kurtosis(m)
        )
        closed_ok = closed_ok and ok_m

    e.check('symbolic_cancellation_m4_to_40', cancel_ok)
    e.check('closed_form_and_bound_id_m4_to_40', closed_ok)
    e.emit(
        'verified_m_max',
        max(checked_ms),
        note='Highest m in exact algebraic check',
    )

    # 2. Emit exact Table 1 values for m = 4, 5, 6, 7, 8, 10, 12, 20, 50, 100.
    for m in (4, 5, 6, 7, 8, 10, 12):
        m2, _, kmax = extremal_moments(m)
        e.emit(
            f'slice_size_m{m}',
            comb(2 * m, m),
            note=f'|Omega_{m}| = C({2*m}, {m})',
        )
        e.emit(
            f'm2_m{m}_frac',
            fmt_frac(m2),
            note=f'Exact rational M_2 at m={m}',
        )
        e.emit(
            f'kmax_m{m}_frac',
            fmt_frac(kmax),
            note=f'Exact rational M_4/M_2^2 at m={m}',
        )
        e.emit(
            f'kmax_m{m}_dec',
            float(kmax),
            fmt='.4f',
            note=f'Decimal M_4/M_2^2 at m={m}',
        )

    for m in (20, 50, 100):
        _, _, kmax = extremal_moments(m)
        e.emit(
            f'kmax_m{m}_dec',
            float(kmax),
            fmt='.4f',
            note=f'Decimal M_4/M_2^2 at m={m}',
        )

    # Exact chi_1^2 - 1 asymptote (Gaussian moments E[Z^{2r}] = (2r-1)!!).
    gauss_m = {0: 1, 2: 1, 4: 3, 6: 15, 8: 105}
    chi_e2 = gauss_m[4] - 2 * gauss_m[2] + gauss_m[0]
    chi_e4 = (
        gauss_m[8]
        - 4 * gauss_m[6]
        + 6 * gauss_m[4]
        - 4 * gauss_m[2]
        + gauss_m[0]
    )
    asymptote_kurt = Fraction(chi_e4, chi_e2 * chi_e2)
    _, _, k100 = extremal_moments(100)
    e.emit(
        'asymptote_limit',
        asymptote_kurt.numerator,
        note='Exact kurtosis E[(Z^2-1)^4]/E[(Z^2-1)^2]^2 = 60/4 = 15',
    )
    e.emit(
        'asymptote_limit_dec',
        float(asymptote_kurt),
        fmt='.4f',
        note='Decimal asymptote 15.0000',
    )
    e.emit(
        'gap_to_15_m100',
        float(asymptote_kurt - k100),
        fmt='.4f',
        note='15 - K_max(100)',
    )

    # 3. Exact boundary weights at n = 8 (m = 4, u = 0).
    al8, be8, ga8, de8 = weights(8)
    e.emit('alpha_n8', fmt_frac(al8), note='Exact alpha(8)')
    e.emit('beta_n8', fmt_frac(be8), note='Exact beta(8)')
    e.emit('gamma_n8', fmt_frac(ga8), note='Exact gamma(8)')
    e.emit('delta_n8', fmt_frac(de8), note='Exact delta(8)')
    e.emit('const_c_n8', fmt_frac(const_c(8)), note='Exact C_8')

    # 4. Exact m=4 boundary slice details and Table 2 benchmark families.
    b4_end = Fraction(4**2) - Fraction(16, 7)
    b4_mid = Fraction(0) - Fraction(16, 7)
    e.check('b4_endpoint_val', b4_end == Fraction(96, 7))
    e.check('b4_midpoint_val', b4_mid == Fraction(-16, 7))
    e.emit('b4_endpoint', fmt_frac(b4_end), note='b_4 = b_0 = 96/7 at m=4')
    e.emit('b4_midpoint', fmt_frac(-b4_mid), note='|b_2| = 16/7 at m=4')
    e.emit('b4_mid_count', comb(4, 2)**2, note='C(4,2)^2 = 36 balanced crossings on Omega_4')

    pair_m4, ch_pair = slice_audit_matrix(block_raw(8, 2))
    blk3_m4, ch_blk3 = slice_audit_matrix(block_raw(8, 3))
    blk4_m4, ch_blk4 = slice_audit_matrix(block_raw(8, 4))

    pert_raw = block_raw(8, 4)
    for k, i in enumerate((0, 1, 4, 5)):
        j = (0, 1, 4, 5)[(k + 1) % 4]
        pert_raw[i][j] += (-1)**k
        pert_raw[j][i] = pert_raw[i][j]
    pert_m4, ch_pert = slice_audit_matrix(pert_raw)

    dense_raw = [
        [((i + j + 1)**2 + 3 * i * j) % 17 - 8 if i != j else 0
         for j in range(8)]
        for i in range(8)
    ]
    dense_m4, ch_dense = slice_audit_matrix(dense_raw)

    _, _, kmax4 = extremal_moments(4)
    e.check('m4_pair_exact', pair_m4 == Fraction(13, 12))
    e.check('m4_blk4_attains', blk4_m4 == kmax4 and all(c == 0 for c in ch_blk4))
    e.check(
        'm4_strict_gaps',
        max(pair_m4, blk3_m4, pert_m4, dense_m4) < kmax4,
    )

    cut_ties = 0
    for subset in combinations(range(8), 4):
        if 0 not in subset:
            continue
        s_set = set(subset)
        mat = [
            [1 if (i != j and i in s_set and j in s_set) else 0
             for j in range(8)]
            for i in range(8)
        ]
        k_val, ch_val = slice_audit_matrix(mat)
        assert k_val == kmax4 and all(c == 0 for c in ch_val)
        cut_ties += 1
    e.check('all_35_m4_half_slices_tie', cut_ties == 35)
    e.emit('m4_half_slice_pairs', cut_ties, note='C(8,4)/2 = 35 unordered cuts')

    for tag, kval, ch in [
        ('pair', pair_m4, ch_pair),
        ('dense', dense_m4, ch_dense),
        ('blk3', blk3_m4, ch_blk3),
        ('pert', pert_m4, ch_pert),
        ('blk4', blk4_m4, ch_blk4),
    ]:
        e.emit(f'm4_{tag}_kurt_dec', float(kval), fmt='.4f', note=f'm=4 {tag} dec')
        e.emit(
            f'm4_{tag}_deficit_dec',
            float(sum(ch)),
            fmt='.4f',
            note=f'm=4 {tag} total deficit',
        )
        for cname, cval in zip(('eh', 'ew', 'ez', 'ej'), ch):
            e.emit(
                f'm4_{tag}_{cname}_dec',
                float(cval),
                fmt='.4f',
                note=f'm=4 {tag} {cname} channel',
            )
    e.emit('m4_pair_kurt_frac', fmt_frac(pair_m4), note='m=4 pair exact 13/12')
    e.emit('m4_blk3_kurt_frac', fmt_frac(blk3_m4), note='m=4 3-block exact 31/6')

    # Exact rational polynomial verification of asymptotic remainder and
    # all-m monotonicity for m >= 5 (K_{m+1} > K_m).
    def poly_mul(pa: list[Fraction], pb: list[Fraction]) -> list[Fraction]:
        out = [Fraction(0)] * (len(pa) + len(pb) - 1)
        for ia, va in enumerate(pa):
            for ib, vb in enumerate(pb):
                out[ia + ib] += va * vb
        return out

    def poly_sub(pa: list[Fraction], pb: list[Fraction]) -> list[Fraction]:
        ln = max(len(pa), len(pb))
        return [
            (pa[i] if i < len(pa) else Fraction(0))
            - (pb[i] if i < len(pb) else Fraction(0))
            for i in range(ln)
        ]

    def poly_shift(pa: list[Fraction], c: int) -> list[Fraction]:
        out = [Fraction(0)] * len(pa)
        pw = [Fraction(1)]
        step = [Fraction(c), Fraction(1)]
        for coeff in pa:
            for idx, val in enumerate(pw):
                out[idx] += coeff * val
            pw = poly_mul(pw, step)
        return out

    poly_p = poly_mul(
        [Fraction(-3), Fraction(2)],
        [
            Fraction(-20),
            Fraction(156),
            Fraction(-438),
            Fraction(493),
            Fraction(-213),
            Fraction(30),
        ],
    )
    poly_d = poly_mul(
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        poly_mul(
            [Fraction(-1), Fraction(1)],
            poly_mul(
                [Fraction(-7), Fraction(2)],
                [Fraction(-5), Fraction(2)],
            ),
        ),
    )

    # Check P(m) - (15 D(m) - 24 D(m)/m + 17 D(m)/m^2) = 62 m^3 - 217 m^2 + 87 m + 60.
    rem_poly = poly_sub(
        poly_p,
        poly_sub(
            [15 * x for x in poly_d],
            poly_sub(
                [24 * x for x in poly_d[1:]],
                [17 * x for x in poly_d[2:]],
            ),
        ),
    )
    while rem_poly and rem_poly[-1] == 0:
        rem_poly.pop()
    e.check(
        'asymptotic_remainder_poly',
        len(rem_poly) == 4
        and all(x.denominator == 1 for x in rem_poly)
        and rem_poly[3] > 0,
    )
    e.emit('rem_c0', int(rem_poly[0]), note='Constant term of asymptotic remainder numerator')
    e.emit('rem_c1', int(rem_poly[1]), note='Linear coeff of asymptotic remainder numerator')
    e.emit('rem_c2', int(-rem_poly[2]), note='Magnitude of quadratic coeff in remainder numerator')
    e.emit('rem_c3', int(rem_poly[3]), note='Cubic coeff of asymptotic remainder numerator')

    # Check K_4 > K_5 boundary dip cross-multiplication.
    _, _, km4 = extremal_moments(4)
    _, _, km5 = extremal_moments(5)
    dip_lhs = km4.numerator * km5.denominator
    dip_rhs = km5.numerator * km4.denominator
    e.check('m4_gt_m5_dip', dip_lhs > dip_rhs)
    e.emit('dip_lhs', dip_lhs, note='1675 * 125 = 209375 for K_4 > K_5')
    e.emit('dip_rhs', dip_rhs, note='1407 * 144 = 202608 for K_4 > K_5')

    # Exact division of P(m+1)D(m) - P(m)D(m+1) by m(2m - 5), expanded in t = m - 5.
    diff_num = poly_sub(
        poly_mul(poly_shift(poly_p, 1), poly_d),
        poly_mul(poly_p, poly_shift(poly_d, 1)),
    )
    assert diff_num[0] == 0
    diff_div_m = diff_num[1:]
    quot_m: list[Fraction] = []
    rem_cur = list(diff_div_m)
    for deg in range(len(rem_cur) - 1, 0, -1):
        qval = rem_cur[deg] / 2
        quot_m.append(qval)
        rem_cur[deg] -= 2 * qval
        rem_cur[deg - 1] += 5 * qval
    assert rem_cur[0] == 0
    quot_m.reverse()
    quot_t = poly_shift(quot_m, 5)
    while quot_t and quot_t[-1] == 0:
        quot_t.pop()
    e.check(
        'monotone_m_ge_5_poly_pos',
        len(quot_t) == 9
        and all(c.denominator == 1 and c > 0 for c in quot_t),
    )
    for deg_idx, coeff in enumerate(quot_t):
        e.emit(
            f'mono_c{deg_idx}',
            int(coeff),
            note=f't^{deg_idx} coeff of (P(m+1)D(m)-P(m)D(m+1))/(m(2m-5)) in t=m-5',
        )

    # Full slice enumeration check at m = 5 (252 vectors), plus grouped
    # hypergeometric block counts at m = 6 (924 vectors).
    m5_ok = True
    for length in range(2, 6):
        k_val, _ = slice_audit_matrix(block_raw(10, length))
        _, _, kmax5 = extremal_moments(5)
        m5_ok = m5_ok and (k_val == kmax5 if length == 5 else k_val < kmax5)
    e.check('m5_full_slice_blocks', m5_ok)
    e.emit(
        'm5_blk4_dec',
        float(block_kurtosis(5, 4)),
        fmt='.4f',
        note='m=5 4-block kurtosis',
    )

    m6_ok = True
    for length in range(2, 7):
        k_val = block_kurtosis(6, length)
        _, _, kmax6 = extremal_moments(6)
        m6_ok = m6_ok and (k_val == kmax6 if length == 6 else k_val < kmax6)
    e.check('m6_block_checks', m6_ok)

    # Small-m boundary remark values (m = 2 and m = 3).
    _, _, kmax2 = extremal_moments(2)
    _, _, kmax3 = extremal_moments(3)
    e.check('small_m_values', kmax2 == Fraction(3, 2) and kmax3 == Fraction(73, 9))
    e.emit('slice_size_m2', comb(4, 2), note='|Omega_2| = 6')
    e.emit('slice_size_m3', comb(6, 3), note='|Omega_3| = 20')
    e.emit('kmax_m2_frac', fmt_frac(kmax2), note='Half-slice kurtosis at m=2')
    e.emit('kmax_m3_frac', fmt_frac(kmax3), note='Half-slice kurtosis at m=3')
    e.emit('kmax_m3_dec', float(kmax3), fmt='.4f', note='Decimal 73/9 at m=3')

    e.save()


if __name__ == '__main__':
    main()
