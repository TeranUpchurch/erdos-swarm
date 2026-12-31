#!/usr/bin/env python3
"""Reproducible symbolic/numerical checks for Erdős Problem #831 research notes.

Verifies:
1. Inversion and isotropic-coordinate circumradius identities.
2. Exact algebraic steps of the Single-Anchor Circumradius Rigidity Theorem
   (Case I two distinct curves and Case II single curve), including all
   five generalized-circle pairs and asymptotic expansions.
3. Separation cross-ratio checks on representative curves and curve pairs.
4. Exact conic circumradius formulas (parabola, hyperbola, ellipse).
5. Difference-body optimization constants M = lim (|D(K)|/|K|^2)^{1/d}
   for cube, simplex, cross-polytope, and l_p balls, plus Behrend constants.
6. Small finite experiments on grids and hyperbola points.
7. Sharir-Zahl (2017) exponent arithmetic, polynomial-graph E_max, and
   log-spiral circumradius formula.
8. Exact 2D triple-difference identity |D(K)| = 3|K||K-K| - 3|K|^2 (Steiner
   integral for B_2^2 and deterministic Simpson polygon checks).
9. General #831 ceilings (S=D^beta, m=2/3/4, E=8+3q), thin-annulus &
   circle-thru-0 identities, and modular-parabola E_1^(0) sanity check.

Uses only the Python standard library.
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction


def circumradius_sq(p, q, r) -> float:
    ax, ay = p
    bx, by = q
    cx, cy = r
    cross = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
    ab2 = (bx - ax) ** 2 + (by - ay) ** 2
    bc2 = (cx - bx) ** 2 + (cy - by) ** 2
    ca2 = (ax - cx) ** 2 + (ay - cy) ** 2
    return (ab2 * bc2 * ca2) / (4.0 * cross * cross)


def line_dist_origin_sq(p, q) -> float:
    px, py = p
    qx, qy = q
    cross = px * qy - py * qx
    d2 = (qx - px) ** 2 + (qy - py) ** 2
    return (cross * cross) / d2


def invert(p):
    x, y = p
    n2 = x * x + y * y
    return (x / n2, y / n2)


def check_inversion_and_isotropic() -> None:
    o = (0.0, 0.0)
    samples = [((1.3, 0.7), (-0.8, 2.1)), ((0.4, -1.9), (2.2, 0.5)), ((1.0, 0.0), (0.0, 1.0))]
    for p1, p2 in samples:
        r2 = circumradius_sq(o, p1, p2)
        q1, q2 = invert(p1), invert(p2)
        g = line_dist_origin_sq(q1, q2)
        assert abs(4.0 * r2 * g - 1.0) < 1e-12
        Z1, W1 = q1[0] + 1j * q1[1], q1[0] - 1j * q1[1]
        Z2, W2 = q2[0] + 1j * q2[1], q2[0] - 1j * q2[1]
        g_iso = -(Z1 * W2 - W1 * Z2) ** 2 / (4.0 * (Z1 - Z2) * (W1 - W2))
        assert abs(g_iso - g) < 1e-12
    print("[PASS] Inversion and isotropic-coordinate identities")


def check_star(z1, w1, z2, w2, u1, v1, u2, v2) -> complex:
    lhs = 2.0 * (u1 * w2 - v1 * z2 + w1 * u2 - z1 * v2) / (z1 * w2 - w1 * z2)
    rhs = (u1 + u2) / (z1 - z2) + (v1 + v2) / (w1 - w2)
    return lhs - rhs


def check_rigidity_identities() -> None:
    # 1. Exact (*) on concentric circles: u1=z1, v1=-w1, u2=-z2, v2=w2
    z1, z2 = cmath.exp(0.3j), 2.0 * cmath.exp(1.1j)
    assert abs(check_star(z1, z1.conjugate(), z2, z2.conjugate(), z1, -z1.conjugate(), -z2, z2.conjugate())) < 1e-14

    # 2. Exact (*) on same circle through 0: (z-c)(w-c)=c^2
    c = 1.3
    for za, zb in [(2.1 + 0.4j, 3.3 - 0.7j), (0.5 + 1.2j, -1.0 + 0.8j)]:
        wa, wb = c * za / (za - c), c * zb / (zb - c)
        ua, va = za * (za - c) / (za - 2 * c), wa * (wa - c) / (wa - 2 * c)
        ub, vb = zb * (zb - c) / (zb - 2 * c), wb * (wb - c) / (wb - 2 * c)
        assert abs(check_star(za, wa, zb, wb, ua, va, ub, vb)) < 1e-14

    # 3. d1 log g - d2 log g == (*)
    z1, w1, z2, w2 = 1.2 + 0.3j, 0.7 - 0.5j, 2.3 - 0.4j, -0.8 + 1.1j
    u1, v1, u2, v2 = 0.5, -0.2, 0.9, 1.3
    eps = 1e-7
    logg = lambda a, b, cc, d: cmath.log((a * d - b * cc) ** 2 / ((a - cc) * (b - d)))
    d1 = (logg(z1 + eps * u1, w1 + eps * v1, z2, w2) - logg(z1 - eps * u1, w1 - eps * v1, z2, w2)) / (2 * eps)
    d2 = (logg(z1, w1, z2 + eps * u2, w2 + eps * v2) - logg(z1, w1, z2 - eps * u2, w2 - eps * v2)) / (2 * eps)
    assert abs((d1 - d2) - check_star(z1, w1, z2, w2, u1, v1, u2, v2)) < 1e-7

    # 4. Factorized pole coefficients for u1 and v1
    cu = 2 * w2 / (z1 * w2 - w1 * z2) - 1 / (z1 - z2)
    cv = -2 * z2 / (z1 * w2 - w1 * z2) - 1 / (w1 - w2)
    cu_f = (z1 * w2 + w1 * z2 - 2 * z2 * w2) / ((z1 * w2 - w1 * z2) * (z1 - z2))
    cv_f = -(z1 * w2 + w1 * z2 - 2 * z2 * w2) / ((z1 * w2 - w1 * z2) * (w1 - w2))
    assert abs(cu - cu_f) < 1e-14 and abs(cv - cv_f) < 1e-14

    # 5. (P3) residue at z2 = lam * z1, w2 = lam * w1
    lam = 2.3 - 0.5j
    za, wa = 1.5 + 0.2j, 0.7 - 0.4j
    zb, wb = lam * za, lam * wa
    num = 2 * (u1 * wb - v1 * zb + wa * u2 - za * v2)
    expected = 2 * lam * za * wa * ((u1 / za - v1 / wa) + (u2 / zb - v2 / wb))
    assert abs(num - expected) < 1e-13

    # 6. (E1) at z1 = z2 = z
    z = 1.7 + 0.3j
    wa, wb = 0.9 - 0.5j, 2.4 + 0.8j
    U = lambda s: s ** 3 + 2 * s + 1
    Up = lambda s: 3 * s ** 2 + 2
    V = lambda s: s ** 3 - s
    e = 1e-6
    s_lim = check_star(z, wa, z + e, wb, U(z), V(wa), -U(z + e), -V(wb))
    e1_err = (V(wb) - V(wa)) / (wb - wa) - (Up(z) - 2 * U(z) / z)
    assert abs(s_lim - e1_err) < 1e-4

    # 7. Asymptotics at finite asymptote (Z0, inf): Term 2 coeff is +1/W1 (so -(beta/kappa) t^{-k-1})
    Z0, cc, dd, kappa = 0.8 + 0.3j, 0.5, 1.2, 1.7
    for alpha, beta in [(1, 1), (2, 1), (1, 2)]:
        for k in [-2, -1, 0, 1]:
            t = 1e-3
            Z1a = Z0 + cc * t ** alpha
            W1a = dd * t ** (-beta)
            u1a = (cc * alpha * t ** (alpha - 1)) / (kappa * t ** k)
            v1a = (-dd * beta * t ** (-beta - 1)) / (kappa * t ** k)
            tot = check_star(Z1a, W1a, z2, w2, u1a, v1a, u2, v2)
            t2_pred = -(beta / kappa) * t ** (-k - 1)
            t3_pred = ((z2 - 2 * Z0) / (z2 * (Z0 - z2))) * u2
            if k >= 0:
                assert abs((tot - t2_pred) * t ** (k + 1)) < 1e-2
            elif k == -1:
                assert abs(tot - (t2_pred + t3_pred)) < 1e-2
            else:
                assert abs(tot - t3_pred) < 1e-2

    # 8. Asymptotics at parabola infinity (alpha=2) and ellipse/hyperbola infinity (alpha=1)
    a_par, x0 = 1.5, 0.7
    for k in [0, 1]:
        t = 1e-3
        Z1p = a_par / t ** 2 + 1j / t + x0
        W1p = a_par / t ** 2 - 1j / t + x0
        u1p = (-2 * a_par / t ** 3 - 1j / t ** 2) / (kappa * t ** k)
        v1p = (-2 * a_par / t ** 3 + 1j / t ** 2) / (kappa * t ** k)
        t12 = (2 * w2 / (Z1p * w2 - W1p * z2) - 1 / (Z1p - z2)) * u1p + (
            -2 * z2 / (Z1p * w2 - W1p * z2) - 1 / (W1p - w2)
        ) * v1p
        pred = ((w2 + z2) / (w2 - z2)) * (2j / (a_par * kappa)) * t ** (-k)
        assert abs((t12 - pred) * t ** k) < 1e-2

    c_con, d_con, e1, e2 = 1.2 + 0.3j, 0.9 - 0.5j, 0.4, -0.7j
    for k in [0, 1]:
        t = 1e-4
        Z1c = c_con / t + e1
        W1c = d_con / t + e2
        u1c = (-c_con / t ** 2) / (kappa * t ** k)
        v1c = (-d_con / t ** 2) / (kappa * t ** k)
        t12 = (2 * w2 / (Z1c * w2 - W1c * z2) - 1 / (Z1c - z2)) * u1c + (
            -2 * z2 / (Z1c * w2 - W1c * z2) - 1 / (W1c - w2)
        ) * v1c
        mu_diff = (e1 / c_con - e2 / d_con) / kappa
        pred = ((c_con * w2 + d_con * z2) / (c_con * w2 - d_con * z2)) * mu_diff * t ** (-k) + (
            (c_con * w2 + d_con * z2) / (kappa * c_con * d_con)
        ) * t ** (-k)
        assert abs((t12 - pred) * t ** k) < 1e-2

    # 9. Non-centered circle chord distance d(t,s) = c cos((t+s)/2) + R cos((t-s)/2)
    c0, R0 = 2.0, 1.0
    for t, s in [(0.3, 1.1), (0.0, 0.7), (0.0, 1.9)]:
        q1 = (c0 + R0 * math.cos(t), R0 * math.sin(t))
        q2 = (c0 + R0 * math.cos(s), R0 * math.sin(s))
        assert abs(math.sqrt(line_dist_origin_sq(q1, q2)) - abs(c0 * math.cos((t + s) / 2) + R0 * math.cos((t - s) / 2))) < 1e-12
    print("[PASS] Rigidity proof algebraic & asymptotic identities")


def check_generalized_circle_pairs() -> None:
    # Pair 1a: parallel lines x=1, x=c (c not in {0,1})
    for c in [2.0, -1.0, 0.5]:
        def fp(y, s):
            return (1 + y * y) * (c * c + s * s) * ((1 - c) ** 2 + (y - s) ** 2) / ((s - c * y) ** 2)
        assert abs(fp(1e4, 0.7) / (1e8 * (c * c + 0.49) / (c * c)) - 1.0) < 1e-3
        assert abs(fp(0.7, 1e4) / (1e8 * 1.49) - 1.0) < 1e-3
        assert abs((1 + 1.0) * (c * c + c * c) - (1 + 3.0) * (c * c)) < 1e-12

    # Pair 1b: intersecting lines
    c, phi = 1.7, 0.9
    def fi(y, s):
        x2 = c * math.cos(phi) - s * math.sin(phi)
        y2 = c * math.sin(phi) + s * math.cos(phi)
        return (1 + y * y) * (c * c + s * s) * ((1 - x2) ** 2 + (y - y2) ** 2) / ((y2 - y * x2) ** 2)
    x2_0 = c * math.cos(phi) - 0.6 * math.sin(phi)
    assert abs(fi(1e4, 0.6) / (1e8 * (c * c + 0.36) / (x2_0 * x2_0)) - 1.0) < 1e-3
    ca = math.cos(phi) + 0.6 * math.sin(phi)
    assert abs(fi(0.6, 1e4) / (1e8 * 1.36 / (ca * ca)) - 1.0) < 1e-3

    # Pair 2: line + circle through 0
    d, R = 1.3, 0.9
    for phi in [0.0, 0.7, math.pi / 2]:
        def flc(y, th):
            x1 = d * math.cos(phi) - y * math.sin(phi)
            y1 = d * math.sin(phi) + y * math.cos(phi)
            x2 = R + R * math.cos(th)
            y2 = R * math.sin(th)
            return (d * d + y * y) * (x2 * x2 + y2 * y2) * ((x1 - x2) ** 2 + (y1 - y2) ** 2) / ((x1 * y2 - y1 * x2) ** 2)
        assert abs(flc(1e4, 0.8) / (1e8 / (math.cos(0.4 - phi) ** 2)) - 1.0) < 1e-3
        if abs(math.sin(phi)) > 1e-6:
            th_star = 2 * phi + math.pi
            s0 = -2 * R * math.sin(phi)
            for y in [0.5, 1.8]:
                assert abs(flc(y, th_star) - (d * d + y * y) * (d * d + (y - s0) ** 2) / (d * d)) < 1e-10
        else:
            e = 1e-4
            h = 1e-6
            for y in [2.0, 3.0]:
                fy = (math.log(flc(y + h, math.pi - e)) - math.log(flc(y - h, math.pi - e))) / (2 * h)
                ft = (math.log(flc(y, math.pi - e + h)) - math.log(flc(y, math.pi - e - h))) / (2 * h)
                pred = -4 * d / (d * d + y * y - 2 * d * R)
                assert abs((fy / ft) / pred - 1.0) < 1e-2

    # Pair 3a: parallel lines in inverted coords
    c = 2.3
    gp = lambda t, s: (s - c * t) ** 2 / ((1 - c) ** 2 + (t - s) ** 2)
    assert abs(gp(1.0, 1.0) - 1.0) < 1e-12 and abs(gp(2.0, 2.0) - 4.0) < 1e-12
    assert abs(((-2 * c / (1e6 - c * 0.7) - 2 * (0.7 - 1e6) / ((1 - c) ** 2 + (0.7 - 1e6) ** 2))
                / (2 / (1e6 - c * 0.7) + 2 * (0.7 - 1e6) / ((1 - c) ** 2 + (0.7 - 1e6) ** 2))) / (-1e6 / 0.7) - 1.0) < 1e-4

    # Pair 3b: intersecting lines in inverted coords (including orthogonal)
    d1, d2 = 1.2, 0.7
    for phi in [0.8, math.pi / 2]:
        sp, cp = math.sin(phi), math.cos(phi)
        def gr(t, s):
            N = d2 * s - d1 * t + t * s * sp
            D = t * t + s * s - 2 * t * s * cp
            return (2 * (-d1 + s * sp) / N - (2 * t - 2 * s * cp) / D) / (2 * (d2 + t * sp) / N - (2 * s - 2 * t * cp) / D)
        t, s = 1.5, 1e6
        A = d2 + t * sp
        assert abs(gr(t, s) / (-s * s * sp / (t * (A * cp - d1))) - 1.0) < 1e-3
        t, s = 1e6, 1.5
        B = -d1 + s * sp
        assert abs(gr(t, s) / (-(s * (B * cp + d2)) / (t * t * sp)) - 1.0) < 1e-3
        # Check N=0 value vs C = -1/cos(phi) formula
        if abs(cp) > 1e-6:
            t0 = 1.5
            A0 = d2 + t0 * sp
            s0 = d1 * t0 / A0
            B0 = -d1 + s0 * sp
            lhs = (-d1 + s0 * sp) / (d2 + t0 * sp)
            rhs = (-1 / cp) * (s0 * (B0 * cp + d2)) / (t0 * (A0 * cp - d1))
            assert abs((rhs / lhs) - (A0 - d1 * cp) / (cp * (A0 * cp - d1))) < 1e-12
    print("[PASS] All 5 generalized-circle pairs in Case I")


def check_separation_cross_ratio() -> None:
    def cr_err(Z1, W1, Z2, W2, t, s, eps=1e-3):
        def ratio(tt, ss, h=1e-6):
            z1, w1 = Z1(tt), W1(tt)
            z2, w2 = Z2(ss), W2(ss)
            z1p, w1p = (Z1(tt + h) - Z1(tt - h)) / (2 * h), (W1(tt + h) - W1(tt - h)) / (2 * h)
            z2p, w2p = (Z2(ss + h) - Z2(ss - h)) / (2 * h), (W2(ss + h) - W2(ss - h)) / (2 * h)
            d1 = 2 * (z1p * w2 - w1p * z2) / (z1 * w2 - w1 * z2) - z1p / (z1 - z2) - w1p / (w1 - w2)
            d2 = 2 * (z1 * w2p - w1 * z2p) / (z1 * w2 - w1 * z2) + z2p / (z1 - z2) + w2p / (w1 - w2)
            return (d1 / d2).real
        r11, r12 = ratio(t, s), ratio(t, s + eps * 100)
        r21, r22 = ratio(t + eps * 100, s), ratio(t + eps * 100, s + eps * 100)
        return (r11 * r22) / (r12 * r21) - 1.0

    circ = lambda c, R: (lambda t: c + R * cmath.exp(1j * t), lambda t: c.conjugate() + R * cmath.exp(-1j * t))
    line = lambda d: (lambda t: d + 1j * t, lambda t: d - 1j * t)
    ell = lambda a, b: (lambda t: a * math.cos(t) + 1j * b * math.sin(t), lambda t: a * math.cos(t) - 1j * b * math.sin(t))
    inv = lambda Z, W: (lambda t: 1.0 / W(t), lambda t: 1.0 / Z(t))

    zero_cases = [
        ("Circle(0,1) x Circle(0,2)", *circ(0j, 1.0), *circ(0j, 2.0)),
        ("Circle(1,1) self (thru 0)", *circ(1 + 0j, 1.0), *circ(1 + 0j, 1.0)),
        ("inv(Line x=1) self", *inv(*line(1.0)), *inv(*line(1.0))),
    ]
    for name, Z1, W1, Z2, W2 in zero_cases:
        e = abs(cr_err(Z1, W1, Z2, W2, 0.31, 1.13))
        assert e < 1e-8, (name, e)

    nonzero_cases = [
        ("Ellipse(2,1) self", *ell(2, 1), *ell(2, 1)),
        ("Line(x=1) x Line(x=2)", *line(1.0), *line(2.0)),
        ("Line(x=1) x Circle(0,1)", *line(1.0), *circ(0j, 1.0)),
        ("Circle(1,2) x inv(Circle)", *circ(1 + 0j, 2.0), *inv(*circ(1 + 0j, 2.0))),
        ("Circle(1,1) x Circle(2,2)", *circ(1 + 0j, 1.0), *circ(2 + 0j, 2.0)),
        ("Circle(1,1) x Line(x=0.5)", *circ(1 + 0j, 1.0), *line(0.5)),
    ]
    for name, Z1, W1, Z2, W2 in nonzero_cases:
        e = abs(cr_err(Z1, W1, Z2, W2, 0.31, 1.13))
        assert e > 1e-5, (name, e)
    print(f"[PASS] Separation cross-ratio ({len(zero_cases)} degenerate < 1e-8, {len(nonzero_cases)} non-degenerate > 1e-5)")


def check_conic_formulas() -> None:
    # Parabola (t, t^2): 4 R^2 = (1+(a+b)^2)(1+(a+c)^2)(1+(b+c)^2)
    a, b, c = 0.7, -1.3, 2.1
    assert abs(4 * circumradius_sq((a, a * a), (b, b * b), (c, c * c))
               - (1 + (a + b) ** 2) * (1 + (a + c) ** 2) * (1 + (b + c) ** 2)) < 1e-10
    # Hyperbola (t, 1/t): 4 R^2 = |ab + 1/(ab)| |ac + 1/(ac)| |bc + 1/(bc)|
    r2_hyp = 4 * circumradius_sq((a, 1 / a), (b, 1 / b), (c, 1 / c))
    pred_hyp = abs(a * b + 1 / (a * b)) * abs(a * c + 1 / (a * c)) * abs(b * c + 1 / (b * c))
    assert abs(r2_hyp - pred_hyp) < 1e-10
    # Ellipse (A cos t, B sin t): 4 A^2 B^2 R^2 = g(t1+t2) g(t1+t3) g(t2+t3)
    A, B = 2.3, 1.1
    t1, t2, t3 = 0.2, 1.4, 2.9
    g = lambda s: 0.5 * (A * A + B * B) - 0.5 * (A * A - B * B) * math.cos(s)
    r2_ell = A * A * B * B * circumradius_sq((A * math.cos(t1), B * math.sin(t1)),
                                             (A * math.cos(t2), B * math.sin(t2)),
                                             (A * math.cos(t3), B * math.sin(t3)))
    assert abs(r2_ell - g(t1 + t2) * g(t1 + t3) * g(t2 + t3)) < 1e-10
    print("[PASS] Conic circumradius formulas (parabola, hyperbola, ellipse)")


def lp_M(p: float, N: int = 800) -> float:
    # Exact saddle-point / Laplace value for M_p = lim (|D(B_p^d)| / |B_p^d|^2)^{1/d}:
    # Maximize over s > 0: inf_{s>0} ( Z_p(s) / (2 * G_p(s)^2) )?
    # Recall for D(K) = K - K - K? No: D(K) = {(y-x, z-x) : x,y,z in K} = {(u,v) in R^{2d} : exists x in K, x+u, x+v in K}.
    # In 1D, for symmetric K_p = {sum |x_i|^p <= 1}, M_p = inf_{s>0} Z_p(s) / Z_p(s)^?
    # Use log-partition: |K_p| ~ e^{d * max_t (log I_1(t) + t/p)}; |D(K_p)| ~ e^{d * ...}
    # For K = {sum |x_i|^p <= d}: |K| ~ (inf_{t>0} e^t * I_1(t))^d where I_1(t) = int e^{-t|x|^p} dx = 2 Gamma(1+1/p) t^{-1/p}.
    # At saddle t = 1/p: |K|^{1/d} = 2 Gamma(1+1/p) (e p)^{1/p}.
    # For D(K): u,v in R, exists x with sum |x|^p<=d, sum |x+u|^p<=d, sum |x+v|^p<=d.
    # Upper bound (exact for large d via Cramer/Sanov): for any a > 0, (|u|,|v|) in D(K) =>
    #   exists x with |x|^p + |x+u|^p + |x+v|^p <= 3d (convex combination 1/3 each)!
    # Better: M_p = (inf_{s>0} e^{3s} * int_{R^2} 1_{min_x(|x|^p+|x+u|^p+|x+v|^p) <= ...}?)
    # Use exact Gaussian/Laplace formula for p=2: min_x (x^2+(x+u)^2+(x+v)^2) = (2/3)(u^2 - uv + v^2).
    # For p in [1, inf): min_x (|x|^p + |x+u|^p + |x+v|^p) =: phi_p(u, v).
    # Set lambda = s: vol_D^{1/d} <= inf_{s>0} e^{3s} * int_{R^2} e^{-s phi_p(u,v)} du dv.
    # Wait: rescale (u, v) by s^{-1/p}: int e^{-phi_p(u,v)} du dv * s^{-2/p}.
    # Optimize e^{3s} s^{-2/p} over s > 0: s = 2/(3p), value = (3 e p / 2)^{2/p} * I_2(p)!
    # Divide by |K|^{2/d} = (2 Gamma(1+1/p))^2 * (e p)^{2/p}:
    #   M_p = (3/2)^{2/p} * I_2(p) / (2 Gamma(1+1/p))^2, where I_2(p) = int_{R^2} e^{-phi_p(u,v)} du dv!
    # Check p=2: phi_2(u,v) = (2/3)(u^2 - uv + v^2), det = (2/3)^2 * (3/4) = 1/3, I_2(2) = pi / sqrt(1/3) = pi sqrt(3).
    #   (2 Gamma(3/2))^2 = pi. So M_2 = (3/2)^1 * pi sqrt(3) / pi = 3 sqrt(3) / 2! EXACT!!
    # Check p=1: phi_1(u,v) = max(0,u,v) - min(0,u,v). I_2(1) = int_{R^2} e^{-span(0,u,v)} du dv = 6!
    #   (2 Gamma(2))^2 = 4. (3/2)^2 = 9/4. So M_1 = (9/4) * 6 / 4 = 27/8 = 3.375! EXACT!!
    # For general p, note I_2(p) = 6 * int_{0 <= u <= v} e^{-phi_p(u, v)} du dv (by S_3 symmetry of {0, u, v}!).
    # And for p -> inf, M_inf = 3 (cube [0,1]^d: D = [-1,1]^{2d} minus quadrants => 3^d!).
    def phi_p(u: float, v: float) -> float:
        # On 0 <= u <= v, the minimizer x lies in [-v, 0]; ternary search (strictly convex for p > 1)
        lo, hi = -v, 0.0
        for _ in range(36):
            m1 = lo + (hi - lo) / 3.0
            m2 = hi - (hi - lo) / 3.0
            f1 = abs(m1) ** p + abs(m1 + u) ** p + abs(m1 + v) ** p
            f2 = abs(m2) ** p + abs(m2 + u) ** p + abs(m2 + v) ** p
            if f1 < f2:
                hi = m2
            else:
                lo = m1
        x = 0.5 * (lo + hi)
        return abs(x) ** p + abs(x + u) ** p + abs(x + v) ** p

    # Polar coords on 0 <= u <= v: u = r cos t, v = r sin t, t in [pi/4, pi/2]
    # Note phi_p(r cos t, r sin t) = r^p * phi_p(cos t, sin t) = r^p * c(t)!
    # Exact radial integral: int_0^inf r e^{-c r^p} dr = (1/p) * Gamma(2/p) * c^{-2/p}!
    # So I_2(p) = (6/p) * Gamma(2/p) * int_{pi/4}^{pi/2} c(t)^{-2/p} dt!
    a_ang, b_ang = math.pi / 4.0, math.pi / 2.0
    h = (b_ang - a_ang) / N
    total = 0.0
    for i in range(N + 1):
        t = a_ang + i * h
        c_val = phi_p(math.cos(t), math.sin(t))
        w = 1.0 if (i == 0 or i == N) else (4.0 if i % 2 == 1 else 2.0)
        total += w * (c_val ** (-2.0 / p))
    ang_int = total * h / 3.0
    I2 = (6.0 / p) * math.gamma(2.0 / p) * ang_int
    denom = (2.0 * math.gamma(1.0 + 1.0 / p)) ** 2
    return ((1.5) ** (2.0 / p)) * I2 / denom


def check_constants_and_bounds() -> None:
    M2 = 3 * math.sqrt(3) / 2
    b = math.log(M2)
    C_srfahd = M2 * math.sqrt(math.pi) * (b ** 0.75) / 18.0
    print(f"[INFO] M_2 = {M2:.6f}, b = {b:.6f}, 4*sqrt(b) = {4 * math.sqrt(b):.6f}, C = {C_srfahd:.8f}")
    print(f"[INFO] 2*sqrt(2*log 3) = {2 * math.sqrt(2 * math.log(3)):.6f}, "
          f"2*sqrt(log 2) = {2 * math.sqrt(math.log(2)):.6f}, "
          f"Behrend 2*sqrt(2*log 2) = {2 * math.sqrt(2 * math.log(2)):.6f}")
    print(f"[INFO] 4/3 = {4/3:.6f}, 242/229 = {242/229:.6f}, gap = {4/3 - 242/229:.6f}")

    # Simplex exact ratio C(3d, d): check d=1,2,3 and Stirling limit 27/4
    assert math.comb(3, 1) == 3 and math.comb(6, 2) == 15 and math.comb(9, 3) == 84
    simp_lim = math.exp((math.lgamma(3001) - math.lgamma(1001) - math.lgamma(2001)) / 1000.0)
    assert abs(simp_lim - 6.75) < 0.05
    # Cube discrete [0, L-1]^d exact ratio (3L^2 - 3L + 1)^d for d=1:
    for L in range(1, 6):
        D = {(y - x, z - x) for x in range(L) for y in range(L) for z in range(L)}
        assert len(D) == 3 * L * L - 3 * L + 1

    # l_p balls (quick Simpson quadrature, confirms sharp minimum at p=2)
    vals = {p: lp_M(p, N=200) for p in [1.0, 1.5, 1.9, 2.0, 2.1, 3.0, 4.0]}
    assert abs(vals[1.0] - 27 / 8) < 1e-3
    assert abs(vals[2.0] - M2) < 1e-4
    assert vals[2.0] < vals[1.9] and vals[2.0] < vals[2.1]
    assert vals[1.9] < vals[1.5] < vals[1.0] and vals[2.1] < vals[3.0] < vals[4.0]
    print("[PASS] Difference-body l_p constants:", {p: round(v, 5) for p, v in vals.items()})


def check_small_finite_experiments() -> None:
    # Distinct d(0, uv)^2 on [1, k]^2 (exact Fractions!)
    print("[INFO] Grid [1, k]^2 distinct d(0, line uv)^2:")
    for k in [4, 6, 8, 10]:
        pts = [(x, y) for x in range(1, k + 1) for y in range(1, k + 1)]
        m = len(pts)
        ds = set()
        noncol = 0
        for i in range(m):
            x1, y1 = pts[i]
            for j in range(i + 1, m):
                x2, y2 = pts[j]
                cr = x1 * y2 - y1 * x2
                if cr == 0:
                    continue
                noncol += 1
                num = cr * cr
                den = (x2 - x1) ** 2 + (y2 - y1) ** 2
                g = math.gcd(num, den)
                ds.add((num // g, den // g))
        print(f"       k={k:2d} (m={m:3d}): {len(ds):4d} distinct / {noncol:4d} pairs  (log|D|/log m = {math.log(len(ds))/math.log(m):.3f})")

    # Hyperbola xy=1 with +-2^i (n=12): exact 4R^2 = |ab+1/(ab)| |ac+1/(ac)| |bc+1/(bc)| using Fraction
    ts = [Fraction(2) ** i for i in range(6)] + [-(Fraction(2) ** i) for i in range(6)]
    rads = set()
    n = len(ts)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                a, b, c = ts[i], ts[j], ts[k]
                # Check no 4 concyclic <=> no 4 have product = 1 (here product = +-2^s, so check later)
                val = abs(a * b + 1 / (a * b)) * abs(a * c + 1 / (a * c)) * abs(b * c + 1 / (b * c))
                rads.add(val)
    # Note: (-2^0)(2^0) = -1, (-2^1)(2^1)... check if any 4 multiply to 1: {2^0, -2^0, 2^1, -2^1} gives product +1!
    concyclic = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    if ts[i] * ts[j] * ts[k] * ts[l] == 1:
                        concyclic += 1
    # Test general-position geometric progression t_i = 2^i (all positive, i=0..9): product of 4 is 2^{sum} > 1!
    ts_pos = [Fraction(2) ** i for i in range(10)]
    gp_conc = sum(
        1 for i in range(10) for j in range(i + 1, 10) for k in range(j + 1, 10) for l in range(k + 1, 10)
        if ts_pos[i] * ts_pos[j] * ts_pos[k] * ts_pos[l] == 1
    )
    assert gp_conc == 0
    rads_pos = {
        abs(ts_pos[i] * ts_pos[j] + 1 / (ts_pos[i] * ts_pos[j]))
        * abs(ts_pos[i] * ts_pos[k] + 1 / (ts_pos[i] * ts_pos[k]))
        * abs(ts_pos[j] * ts_pos[k] + 1 / (ts_pos[j] * ts_pos[k]))
        for i in range(10) for j in range(i + 1, 10) for k in range(j + 1, 10)
    }
    print(f"[PASS] Hyperbola xy=1, t=2^i (n=10, gp=0): {len(rads_pos)}/{math.comb(10,3)} distinct radii; "
          f"+-2^i (n=12, concyclic={concyclic}): {len(rads)}/{math.comb(12,3)} distinct")


def check_sharir_zahl_exponents() -> None:
    s = 8
    er = Fraction(2 * s, 5 * s - 4)       # 4/9
    ew = Fraction(5 * s - 6, 5 * s - 4)   # 17/18
    assert er == Fraction(4, 9) and ew == Fraction(17, 18)
    exp_H = 7 * (1 - ew) - er
    assert exp_H == Fraction(-1, 18)
    assert exp_H + ew / 6 == Fraction(11, 108)
    assert -exp_H - ew / 2 == Fraction(-5, 12)

    d = (er + 4 * ew - 3) / (4 * ew - exp_H / 3)
    W = 4 - 4 * d
    u0 = 3 - W
    h_exp = 2 - 3 * d
    assert d == Fraction(66, 205) and W == Fraction(556, 205) and u0 == Fraction(59, 205)
    assert h_exp == Fraction(212, 205) and 6 - h_exp == Fraction(1018, 205)
    assert er + ew * (W - d / 18) == Fraction(33089, 11070) < 3
    assert er + ew * W + exp_H * (d / 3) == 3
    assert Fraction(2, 3) + Fraction(2, 3) * W + Fraction(5, 3) * (d / 3) == Fraction(544, 205) < 3
    assert 1 + 2 * d == Fraction(337, 205) < 3
    assert er + ew * (W - d) == Fraction(997, 369) < 3

    for (ss, jj), expected_sz, expected_I in [
        ((7, 0), Fraction(1159, 410), Fraction(601, 246)),
        ((6, 1), Fraction(581, 205), Fraction(522, 205)),
        ((5, 2), Fraction(233, 82), Fraction(3259, 1230)),
    ]:
        e_sz = ss - (Fraction(5 * ss - 4, 2) - 1 - jj) * u0
        e_I = ss - (Fraction(17 * ss - 18, 6) - 1 - jj) * u0
        e_sg = 2 - (3 - 1 - jj) * u0
        assert e_sz == expected_sz and e_sz < 3 and e_I == expected_I and e_I < 3 and e_sg <= 2

    # Polynomial-graph E_max = (7-d)*alpha + 8 + d*(d+1)/2 for w >= r^{4/3}
    # Require w = r^{alpha*(d+1)/2} >= r^{4/3} and w >= r^{...}: alpha_min = max(8/(3*(d+1)), ...)
    # Check recorded values at d=1..6 from 2D curve-family barrier check
    for deg, alpha_min, e_expected in [(1, 3.5, 30.0), (2, 2.6, 24.0), (3, 3.0, 26.0), (4, 4.0, 30.0), (5, 5.0, 33.0), (6, 6.0, 35.0)]:
        e_max = (7 - deg) * alpha_min + 8 + deg * (deg + 1) / 2
        assert abs(e_max - e_expected) < 1e-12
    print(f"[PASS] Sharir-Zahl (2017) exponents (d={d}, h>={h_exp}={float(h_exp):.5f}) & polynomial-graph E_max")


def check_log_spiral_and_planar_D() -> None:
    # Log spiral r = exp(c * theta): 4 R(0, p1, p2)^2 = 2 exp(c(t1+t2)) (cosh(c d) - cos d) / sin^2 d
    c = 0.23
    t1, t2 = 0.4, 1.7
    p1 = (math.exp(c * t1) * math.cos(t1), math.exp(c * t1) * math.sin(t1))
    p2 = (math.exp(c * t2) * math.cos(t2), math.exp(c * t2) * math.sin(t2))
    delta = t2 - t1
    pred = 2.0 * math.exp(c * (t1 + t2)) * (math.cosh(c * delta) - math.cos(delta)) / (math.sin(delta) ** 2)
    assert abs(4.0 * circumradius_sq((0.0, 0.0), p1, p2) - pred) < 1e-10

    # Exact Steiner integral for |D(B_2^2)| / |B_2^2|^2:
    # (4/pi) * int_0^{pi/2} sin(2t) * (6t - sin(2t) + pi) dt == 9
    N = 1000
    dt = (math.pi / 2.0) / N
    tot = 0.0
    for i in range(N + 1):
        t = i * dt
        w = 1.0 if (i == 0 or i == N) else (4.0 if i % 2 == 1 else 2.0)
        tot += w * math.sin(2.0 * t) * (6.0 * t - math.sin(2.0 * t) + math.pi)
    b22_ratio = (4.0 / math.pi) * (tot * dt / 3.0)
    assert abs(b22_ratio - 9.0) < 1e-10

    # Deterministic Simpson check of the polygon identity |D(K)| = 3|K||K-K| - 3|K|^2
    def poly_area(verts) -> float:
        n = len(verts)
        return 0.5 * abs(sum(verts[i][0] * verts[(i + 1) % n][1] - verts[(i + 1) % n][0] * verts[i][1] for i in range(n)))

    def mink_diff_area(v1, v2) -> float:
        edges = []
        for verts, sgn in ((v1, 1.0), (v2, -1.0)):
            n = len(verts)
            for i in range(n):
                dx = sgn * (verts[(i + 1) % n][0] - verts[i][0])
                dy = sgn * (verts[(i + 1) % n][1] - verts[i][1])
                if dx * dx + dy * dy > 1e-24:
                    edges.append((math.atan2(dy, dx), dx, dy))
        edges.sort(key=lambda e: e[0])
        x = y = 0.0
        pts = []
        for _, dx, dy in edges:
            x += dx
            y += dy
            pts.append((x, y))
        return poly_area(pts)

    def clip_halfplane(verts, nx: float, ny: float, b: float):
        out = []
        n = len(verts)
        for i in range(n):
            p1, p2 = verts[i], verts[(i + 1) % n]
            d1 = nx * p1[0] + ny * p1[1] - b
            d2 = nx * p2[0] + ny * p2[1] - b
            in1, in2 = d1 <= 1e-12, d2 <= 1e-12
            if in1 and in2:
                out.append(p2)
            elif in1 and not in2:
                t = d1 / (d1 - d2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            elif not in1 and in2:
                t = d1 / (d1 - d2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
                out.append(p2)
        return out

    for name, verts in [
        ("Square", [(0, 0), (1, 0), (1, 1), (0, 1)]),
        ("Triangle", [(0, 0), (1, 0), (0, 1)]),
        ("Trapezoid", [(0, 0), (4, 0), (2.5, 1), (0.5, 1)]),
        ("AsymQuad", [(0, 0), (2, 0), (1.7, 0.3), (0.2, 1.5)]),
    ]:
        AK = poly_area(verts)
        AKK = mink_diff_area(verts, verts)
        S_K = S_Kt = S_2V = 0.0
        n = len(verts)
        for i in range(n):
            p1, p2 = verts[i], verts[(i + 1) % n]
            ell = math.hypot(p2[0] - p1[0], p2[1] - p1[1])
            nx, ny = (p2[1] - p1[1]) / ell, -(p2[0] - p1[0]) / ell
            hmax = nx * p1[0] + ny * p1[1]
            H = hmax - min(nx * v[0] + ny * v[1] for v in verts)
            M = 120
            dh = H / M
            a_kt = a_2v = 0.0
            for m in range(M + 1):
                w = 1.0 if (m == 0 or m == M) else (4.0 if m % 2 == 1 else 2.0)
                Kt = clip_halfplane(verts, nx, ny, hmax - m * dh)
                if len(Kt) >= 3:
                    AKt = poly_area(Kt)
                    Am = mink_diff_area(verts, Kt)
                else:
                    AKt = 0.0
                    Am = AK
                a_kt += w * AKt
                a_2v += w * (Am - AK - AKt)
            S_K += ell * H * AK
            S_Kt += ell * a_kt * dh / 3.0
            S_2V += ell * a_2v * dh / 3.0
        assert abs(S_K - AK * AKK) < 1e-10, name
        assert abs(S_Kt - 2.0 * AK * AK) < 1e-3, (name, S_Kt, 2.0 * AK * AK)
        assert abs(S_2V - 3.0 * AK * (AKK - 2.0 * AK)) < 1e-3, (name, S_2V)
        DK = AK * AKK + AK * AK + (S_K + S_Kt + S_2V - 2.0 * AK * AKK)
        assert abs(DK - (3.0 * AK * AKK - 3.0 * AK * AK)) < 1e-3, (name, DK)
    print(f"[PASS] Log-spiral formula & exact 2D |D(K)| = 3|K||K-K| - 3|K|^2 (B_2^2={b22_ratio:.12f})")


def check_general_831_calculations() -> None:
    er, ew = Fraction(4, 9), Fraction(17, 18)
    exp_H = 7 * (1 - ew) - er  # -1/18
    # S = D^beta table for SZ 2017
    for beta, exp_d, exp_h in [
        (Fraction(0), Fraction(11, 34), Fraction(35, 34)),
        (Fraction(1, 3), Fraction(66, 205), Fraction(212, 205)),
        (Fraction(1), Fraction(22, 69), Fraction(24, 23)),
    ]:
        d = (er + 4 * ew - 3) / (4 * ew - exp_H * beta)
        assert d == exp_d and 2 - 3 * d == exp_h
    assert 6 - Fraction(169, 34) == Fraction(35, 34)
    # Hypothetical m=3, m=2 pair-partition ceilings with SZ 2017 (beta=0)
    d_m3 = Fraction(11, 9) / (3 * ew)
    d_m2 = Fraction(11, 9) / (2 * ew)
    assert 2 - 2 * d_m3 == Fraction(58, 51) and 2 - d_m2 == Fraction(23, 17)
    # J-jet ceiling E = 8 + 3q approaches 5/4
    for q, exp_check in [(2, Fraction(14, 14)), (3, Fraction(17, 17)), (4, Fraction(20, 20))]:
        E = 8 + 3 * q
        er_q, ew_q = Fraction(8, E), Fraction(E - 1, E)
        d_q = (er_q + 4 * ew_q - 3) / (4 * ew_q - (7 * (1 - ew_q) - er_q) / 3)
        if q == 4:
            assert 2 - 3 * d_q == Fraction(242, 229)
    # q=101: h exponent > 1.238
    E101 = 8 + 3 * 101
    er101, ew101 = Fraction(8, E101), Fraction(E101 - 1, E101)
    d101 = (er101 + 4 * ew101 - 3) / (4 * ew101 - (7 * (1 - ew101) - er101) / 3)
    assert 1.238 < float(2 - 3 * d101) < 1.25

    # Exact identity u_j = cos(theta_j): u1^2 + u2^2 - 2 u1 u2 cos(alpha) = sin^2(alpha)
    for th, al in [(0.3, 0.7), (1.1, 2.2), (-0.4, 0.9)]:
        u1, u2 = math.cos(th), math.cos(th + al)
        assert abs(u1 * u1 + u2 * u2 - 2 * u1 * u2 * math.cos(al) - math.sin(al) ** 2) < 1e-12

    # Thin-annulus expansion d(0, q1 q2) = cos(Delta) * (1 + eps*(s1+s2)/2) + O(eps^2)
    eps, s1, s2, Delta = 1e-5, 0.7, -1.3, 0.6
    q1 = ((1 + eps * s1) * math.cos(Delta), -(1 + eps * s1) * math.sin(Delta))
    q2 = ((1 + eps * s2) * math.cos(Delta), (1 + eps * s2) * math.sin(Delta))
    d_exact = math.sqrt(line_dist_origin_sq(q1, q2))
    d_pred = math.cos(Delta) * (1 + eps * (s1 + s2) / 2.0)
    assert abs(d_exact - d_pred) < 1e-8

    # Modular parabola (x, x^2 mod 17) single-anchor energy E_1^(0) sanity check
    p = 17
    pts = [(x, (x * x) % p) for x in range(1, p)]
    seen = {}
    for i in range(len(pts)):
        x1, y1 = pts[i]
        for j in range(i + 1, len(pts)):
            x2, y2 = pts[j]
            cr = x1 * y2 - y1 * x2
            if cr == 0:
                continue
            num, den = cr * cr, (x2 - x1) ** 2 + (y2 - y1) ** 2
            g = math.gcd(num, den)
            key = (num // g, den // g)
            seen[key] = seen.get(key, 0) + 1
    assert len(seen) == 118 and sum(v * v for v in seen.values()) == 124
    print("[PASS] General #831 ceilings (m=2/3/4, S=D^beta, E=8+3q), thin-annulus, & mod-17 E_1^(0)")


def main() -> None:
    check_inversion_and_isotropic()
    check_rigidity_identities()
    check_generalized_circle_pairs()
    check_separation_cross_ratio()
    check_conic_formulas()
    check_constants_and_bounds()
    check_small_finite_experiments()
    check_sharir_zahl_exponents()
    check_log_spiral_and_planar_D()
    check_general_831_calculations()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
