"""
Rigorous Interval-Certified Companion Verification Script for the Manuscript:
  "A Sharp Asymptotic Upper Bound for the Randic Energy of Connected Graphs
   and Partial Resolution of the Gutman--Furtula--Bozkurt Conjecture"

Methodology (see Appendix A of the manuscript):
  * All scalar inequalities, rational-point concavity tangent bounds, closed-form
    constants, trig envelopes, and branch-and-bound pruning steps are evaluated
    in outward-rounded IEEE-754 binary64 interval arithmetic (class `I`), using
    alternating Taylor bounds for trigonometric functions (no reliance on libm
    transcendental accuracy).
  * Every finite residual graph (the 5 non-P_4 connected graphs on n = 4 plus P_4,
    the 4 small generalized stars S_p + K_1 for 2 <= p <= 5, the 22 lollipop
    graphs 4 <= n <= 25, the 124 residual one-hub graphs in Theorem 5.1 plus
    T(2,2,3), and the 80 residual subdivided double suns in Theorem 5.2 ---
    235 strictly-suboptimal graphs plus the 2 equality cases P_4 and T(2,2,3))
    has its Randic energy RE(G) enclosed rigorously in interval arithmetic via
    the polar-decomposition / Hoffman--Wielandt certificate (Lemma A.1).

Run with:  python verify_paper_theorems.py
"""

import math
import random
import time
from fractions import Fraction
from functools import lru_cache

import numpy as np

# =============================================================================
# 0. Outward-rounded IEEE-754 interval arithmetic
# =============================================================================
_dn = lambda x: math.nextafter(float(x), -math.inf)
_up = lambda x: math.nextafter(float(x), math.inf)


class I:
    """Closed real interval [lo, hi] with outward-rounded IEEE-754 operations."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo, self.hi = float(lo), float(hi)
        assert self.lo <= self.hi, (lo, hi)

    @staticmethod
    def of(x):
        if isinstance(x, I):
            return x
        if isinstance(x, Fraction):
            # Exact rational enclosure via integer division scaled by 2^53 if needed,
            # or float conversion widened by 1 ulp on each side (since float(Fraction)
            # in Python is correctly rounded to nearest IEEE-754 binary64!).
            f = float(x)
            return I(_dn(f), _up(f))
        if isinstance(x, int):
            if abs(x) < 2 ** 53:
                return I(float(x))
            f = float(x)
            return I(_dn(f), _up(f))
        if isinstance(x, float):
            return I(x)
        raise TypeError(type(x))

    def __add__(a, b):
        b = I.of(b)
        return I(_dn(a.lo + b.lo), _up(a.hi + b.hi))

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        b = I.of(b)
        return I(_dn(a.lo - b.hi), _up(a.hi - b.lo))

    def __rsub__(a, b):
        return I.of(b) - a

    def __mul__(a, b):
        b = I.of(b)
        ps = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return I(_dn(min(ps)), _up(max(ps)))

    __rmul__ = __mul__

    def recip(a):
        assert a.lo > 0.0 or a.hi < 0.0, f"division by interval containing 0: {a}"
        return I(_dn(1.0 / a.hi), _up(1.0 / a.lo))

    def __truediv__(a, b):
        return a * I.of(b).recip()

    def __rtruediv__(a, b):
        return I.of(b) * a.recip()

    def sqrt(a):
        assert a.hi >= 0.0, f"sqrt of negative interval: {a}"
        lo = 0.0 if a.lo <= 0.0 else max(0.0, _dn(math.sqrt(a.lo)))
        return I(lo, _up(math.sqrt(a.hi)))

    def abs_i(a):
        if a.lo >= 0.0:
            return a
        if a.hi <= 0.0:
            return -a
        return I(0.0, max(-a.lo, a.hi))

    def __repr__(self):
        return f"[{self.lo:.9f}, {self.hi:.9f}]"


def F(a, b=1):
    return I.of(Fraction(a, b))


def isqrt(x):
    return I.of(x).sqrt()


# Certified enclosure of pi (3.14159265358979311599... <= pi <= 3.14159265358979356008...)
PI_I = I(3.141592653589793, _up(3.141592653589793))
SQ2 = isqrt(2)
RS2 = 1 / SQ2
TAU_ODD_I = 2 - 3 * RS2          # RE(S_{(n-1)/2}) - n/sqrt(2)
TAU_EVEN_I = 4 - 3 * SQ2         # strict lower bound for RE(DS_bal) - n/sqrt(2)


def isin_pos(x):
    """Rigorous enclosure of sin(x) for x in [0, pi/2] via alternating Taylor series."""
    x = I.of(x)
    assert 0.0 <= x.lo and x.hi <= 1.6
    # sin is strictly increasing on [0, pi/2] (since pi/2 < 1.5708); evaluate lower
    # Taylor polynomial (degree 19, negative last term) at x.lo and upper (degree 17) at x.hi.
    def poly(t_iv, n_terms):
        s = I(0.0)
        p = I(1.0)
        fact = 1
        for k in range(n_terms):
            deg = 2 * k + 1
            p = p * t_iv if k == 0 else p * t_iv * t_iv
            if k > 0:
                fact *= (2 * k) * (2 * k + 1)
            term = p / fact
            s = s + term if (k % 2 == 0) else s - term
        return s

    lo = max(0.0, poly(I(x.lo), 10).lo)   # last term k=9 is -x^19/19! <= 0 -> lower bound
    hi = min(1.0, poly(I(x.hi), 9).hi)    # last term k=8 is +x^17/17! >= 0 -> upper bound
    return I(lo, hi)


def icos_unit(x):
    """Rigorous enclosure of |cos(x)| for x in [0, pi]."""
    x = I.of(x)
    assert 0.0 <= x.lo and x.hi <= 3.15
    half_pi = PI_I / 2

    def cos_acute(t):
        # t in [0, pi/2], cos is strictly decreasing; alternating Taylor series:
        # k=9 ends at -t^18/18! (lower bound), k=8 ends at +t^16/16! (upper bound).
        def poly(t_iv, n_terms):
            s = I(1.0)
            p = I(1.0)
            fact = 1
            for k in range(1, n_terms + 1):
                p = p * t_iv * t_iv
                fact *= (2 * k - 1) * (2 * k)
                term = p / fact
                s = s + term if (k % 2 == 0) else s - term
            return s

        lo = max(0.0, poly(I(t.hi), 9).lo)
        hi = min(1.0, poly(I(t.lo), 8).hi)
        return I(lo, hi)

    if x.hi <= half_pi.lo:
        return cos_acute(x)
    if x.lo >= half_pi.hi:
        return cos_acute(PI_I - x)
    # Straddles pi/2: |cos(x)| = sin(|pi/2 - x|) <= |pi/2 - x|
    rad = max(_up(half_pi.hi - x.lo), _up(x.hi - half_pi.lo))
    return I(0.0, min(1.0, rad))


def certify_max(f, box, bound, tol=1e-13, max_boxes=3_000_000):
    """Prove sup_{x in box} f(x) <= bound via outward-rounded interval branch-and-bound."""
    stack = [tuple(box)]
    n = 0
    while stack:
        b = stack.pop()
        n += 1
        v = f(*[I(lo, hi) for lo, hi in b])
        if v.hi <= bound:
            continue
        mid = [0.5 * (lo + hi) for lo, hi in b]
        pv = f(*[I(m) for m in mid])
        if pv.lo > bound:
            raise AssertionError(f"Bound {bound} VIOLATED at {mid}: {pv}")
        j = max(range(len(b)), key=lambda i: b[i][1] - b[i][0])
        lo, hi = b[j]
        if hi - lo < tol or n > max_boxes:
            raise AssertionError(f"Could not certify bound {bound} near {b}")
        m = 0.5 * (lo + hi)
        b1, b2 = list(b), list(b)
        b1[j], b2[j] = (lo, m), (m, hi)
        stack.append(tuple(b1))
        stack.append(tuple(b2))
    return n


# =============================================================================
# 1. Vectorized IEEE-754 interval Hoffman--Wielandt / Polar RE(G) certification
#    (Lemma A.1 of Appendix A)
# =============================================================================
def _ia_add(alo, ahi, blo, bhi):
    return np.nextafter(alo + blo, -np.inf), np.nextafter(ahi + bhi, np.inf)


def _ia_sub(alo, ahi, blo, bhi):
    return np.nextafter(alo - bhi, -np.inf), np.nextafter(ahi - blo, np.inf)


def _ia_mul(alo, ahi, blo, bhi):
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf)


def _ia_matmul(Alo, Ahi, Blo, Bhi):
    n, m = Alo.shape
    _, p = Blo.shape
    Clo = np.zeros((n, p), dtype=np.float64)
    Chi = np.zeros((n, p), dtype=np.float64)
    for k in range(m):
        tlo, thi = _ia_mul(Alo[:, k : k + 1], Ahi[:, k : k + 1], Blo[k : k + 1, :], Bhi[k : k + 1, :])
        Clo, Chi = _ia_add(Clo, Chi, tlo, thi)
    return Clo, Chi


def _ia_frob_hi(Mlo, Mhi):
    mag = np.maximum(np.abs(Mlo), np.abs(Mhi))
    sq = np.nextafter(mag * mag, np.inf)
    s = 0.0
    for x in sq.ravel():
        s = _up(s + float(x))
    return _up(math.sqrt(s))


def certify_RE(A):
    """Return rigorous interval enclosure I(lo, hi) of RE(G) for 0-1 adjacency matrix A."""
    n = A.shape[0]
    deg = A.sum(1)
    assert np.all(deg >= 1) and np.all(deg < 2 ** 26)
    prod = np.outer(deg, deg)  # exact integer products (< 2^52)
    sq_lo = np.nextafter(np.sqrt(prod), -np.inf)
    sq_hi = np.nextafter(np.sqrt(prod), np.inf)
    with np.errstate(divide="ignore"):
        Rlo = np.where(A > 0, np.nextafter(1.0 / sq_hi, -np.inf), 0.0)
        Rhi = np.where(A > 0, np.nextafter(1.0 / sq_lo, np.inf), 0.0)
    Rf = 0.5 * (Rlo + Rhi)
    lam, V = np.linalg.eigh(Rf)

    # Residual R * V - V * diag(lam)
    RVlo, RVhi = _ia_matmul(Rlo, Rhi, V, V)
    VLlo, VLhi = _ia_mul(V, V, lam[None, :], lam[None, :])
    Reslo, Reshi = _ia_sub(RVlo, RVhi, VLlo, VLhi)
    eps1 = _ia_frob_hi(Reslo, Reshi)

    # Orthogonality defect V^T V - I
    VTlo, VThi = _ia_matmul(V.T, V.T, V, V)
    Eye = np.eye(n, dtype=np.float64)
    E2lo, E2hi = _ia_sub(VTlo, VThi, Eye, Eye)
    eps2 = _ia_frob_hi(E2lo, E2hi)
    assert eps2 < 0.5, f"Orthogonality defect >= 0.5: {eps2}"

    # Lemma A.1: ||Q^T R Q - Lambda||_F <= eps1 + (1 + max_i |lam_i|) * eps2
    lam_max = float(np.max(np.abs(lam)))
    frob_err = _up(eps1 + _up(_up(1.0 + lam_max) * eps2))
    re_err = _up(_up(math.sqrt(n)) * frob_err)

    s_lo, s_hi = 0.0, 0.0
    for x in np.abs(lam):
        s_lo = _dn(s_lo + float(x))
        s_hi = _up(s_hi + float(x))
    return I(_dn(s_lo - re_err), _up(s_hi + re_err))


def ref_I(n):
    """Rigorous interval enclosure of RE(S_{(n-1)/2}) (odd n) or RE(DS_bal) (even n)."""
    if n % 2 == 1:
        return 2 + SQ2 * ((n - 1) // 2 - 1)
    b = (n - 2) // 2
    p, q = b // 2, b - b // 2
    if p == 0:
        return I(3.0)
    a, bb = F(1, p + 1), F(1, q + 1)
    rad = 1 + a * bb - F(1, 2) * (a.sqrt() - bb.sqrt()) * (a.sqrt() - bb.sqrt())
    return 2 * (1 + rad.sqrt()) + SQ2 * (p + q - 2)


CERTIFIED_GRAPHS = []


def certify_strictly_below_ref(A, n, label):
    re_iv = certify_RE(A)
    rf_iv = ref_I(n)
    margin = rf_iv.lo - re_iv.hi
    assert margin > 0.0, f"FAILED strict inequality for {label}: RE={re_iv}, ref={rf_iv}"
    CERTIFIED_GRAPHS.append((margin, re_iv.hi - re_iv.lo, label))
    return margin


# =============================================================================
# 2. Analytical & Interval Bounds in Section 2, Section 3, and Section 5.2
# =============================================================================
def hub_excess_I(p, s, d, c):
    al = F(p, d)
    be = F(s, d)
    c = I.of(c)
    if p >= 1:
        t1 = ((1 + al) / 2 + be + c + (2 * (be + c)).sqrt()).sqrt()
        t2 = ((1 + al) / 2 + be + (2 * be).sqrt()).sqrt()
        return t1 + t2 - (3 + s) * RS2
    return (be + c).sqrt() + be.sqrt() - (1 + s) * RS2


def tangent_upper_F_gamma(gamma_frac, a0_frac):
    """Interval evaluation of the concavity tangent upper bound on [0, 1]:
       max_{a in [0,1]} (F_g(a0) + F_g'(a0) * (a - a0))."""
    g = I.of(gamma_frac)
    a0 = I.of(a0_frac)
    u1 = ((1 + a0) / 2).sqrt()
    du1 = 1 / (4 * u1)
    h = (1 + a0) / 2 + g * (1 - a0) + (2 * g * (1 - a0)).sqrt()
    dh = F(1, 2) - g - (2 * g).sqrt() / (2 * (1 - a0).sqrt())
    u2 = h.sqrt()
    du2 = dh / (2 * u2)
    v0 = u1 + u2 - 3 * RS2
    dv0 = du1 + du2
    e0 = v0 - a0 * dv0          # value of tangent at a = 0
    e1 = v0 + (1 - a0) * dv0    # value of tangent at a = 1
    return I(min(e0.lo, e1.lo), max(e0.hi, e1.hi))


def a_of(d):
    return F(1, 4) + F(1, 2 * d)


E1_I = lambda d: a_of(d).sqrt() - RS2
T5_I = (5 + 2 * isqrt(5)).sqrt() / 2 + (1 + isqrt(3)) * RS2 - 5 * RS2
Q_I = 2 * SQ2 - 1 - isqrt(3)


def etaP_short_I(d, L):
    """Rigorous interval upper bound for pendant path block excess, L in {3, 4, 5}."""
    a = a_of(d)
    if L == 3:
        return (a + F(1, 2) + (2 * a - F(1, 2)).sqrt()).sqrt() + isqrt(3) / 2 - 3 * RS2
    if L == 4:
        return (a + F(3, 4) + (3 * a - F(1, 4)).sqrt()).sqrt() + (1 + RS2).sqrt() - 4 * RS2
    if L == 5:
        # Convex polynomial certificate P(s0) = (s0^2 - T)^2 - 8*sqrt(D)*s0 - 4*S2 > 0
        # for the 3x3 block O_3(a_d): T = a + 1, S2 = a + 1/16, D = a/8 - 1/32.
        T = a + 1
        S2_min = a + F(1, 16)
        D = a / 8 - F(1, 32)
        s0 = F(1852149, 1000000) if d == 3 else (F(18057311, 10000000) if d == 4 else (T + 2 * (3 * S2_min).sqrt()).sqrt())
        if d in (3, 4):
            assert (s0 * s0 - T).lo > 0.0
            P_val = (s0 * s0 - T) * (s0 * s0 - T) - 8 * D.sqrt() * s0 - 4 * S2_min
            assert P_val.lo > 0.0, f"Cubic trace-sqrt certificate failed for d={d}: {P_val}"
        return s0 + (5 + 2 * isqrt(5)).sqrt() / 2 - 5 * RS2
    raise ValueError(L)


def m_I(p):
    x = F(1, p + 1)
    return (1 + x.sqrt()).sqrt() + (F(5, 4) + (1 + x / 2).sqrt()).sqrt() - 2 * SQ2


def section_1_and_2():
    print("[1] Certifying continuous & rational-tangent bounds (Lemma 3.1, Theorem 3.3)...")
    # Rational-point concavity tangent certificates (computer-free hand proofs in text)
    t_13 = tangent_upper_F_gamma(Fraction(1, 3), Fraction(14, 19))
    t_12 = tangent_upper_F_gamma(Fraction(1, 2), Fraction(13, 24))
    t_512 = tangent_upper_F_gamma(Fraction(5, 12), Fraction(9, 14))
    assert t_13.hi < -0.016826
    assert t_12.hi < 0.051864 and (t_12 - 2 * (-E1_I(3))).hi < -0.07135
    assert t_512.hi < 0.016497 and (t_512 - (-E1_I(3))).hi < -0.04511

    # Exact vertex extrema on Omega for s_w = 1, p_w >= 1, k_w >= 1 at (p, s, d) = (1, 1, 3)
    s1_r0_vtx = (F(10, 9) + 2 * SQ2 / 3).sqrt() + (1 + F(2, 3).sqrt()).sqrt() - 2 * SQ2
    s1_rk_vtx = F(13, 6).sqrt() + (1 + F(2, 3).sqrt()).sqrt() - 2 * SQ2
    assert s1_r0_vtx.hi < -0.047502 and s1_rk_vtx.hi < -0.008692

    # Independent interval branch-and-bound verification of sharp 6-digit suprema
    f_r0 = lambda a: ((1 + a) / 2).sqrt() + ((5 + a) / 6 + (2 * (1 - a) / 3).sqrt()).sqrt() - 3 * RS2
    f_rk = lambda a: ((1 + a) / 2).sqrt() + (1 + (1 - a).sqrt()).sqrt() - 3 * RS2
    f_5c = lambda a: ((1 + a) / 2).sqrt() + ((11 + a) / 12 + (5 * (1 - a) / 6).sqrt()).sqrt() - 3 * RS2
    n1 = certify_max(f_r0, [(0.0, 1.0)], -0.016827)
    n2 = certify_max(f_rk, [(0.0, 1.0)], 0.051643)
    n3 = certify_max(f_rk, [(0.75, 1.0)], 0.038840)
    n4 = certify_max(f_5c, [(0.0, 1.0)], 0.016179)

    def certify_omega(den, bound):
        # Certify BOTH (a) exact concavity directional derivatives at (1/3, 1/3) < 0,
        # AND (b) direct non-degenerate triangle (al, be) interval branch-and-bound <= bound.
        g = F(1, den)
        # Directional derivatives of h1 and h2 at (1/3, 1/3) along v1=(-1,-1) and v2=(2,-1)
        dh2_da, dh2_db = F(1, 2), 1 + F(3, 2).sqrt()
        assert (-dh2_da - dh2_db).hi < 0.0 and (2 * dh2_da - dh2_db).hi < 0.0
        rad0 = (2 * (F(1, 3) + g * F(1, 3))).sqrt()
        dh1_da = F(1, 2) - g - g / rad0
        dh1_db = 1 - g + (1 - g) / rad0
        assert (-dh1_da - dh1_db).hi < 0.0 and (2 * dh1_da - dh1_db).hi < 0.0

        stack = [((0.0, 1.0), (0.0, _up(1.0 / 3.0)))]
        n = 0
        while stack:
            (alo, ahi), (blo, bhi) = stack.pop()
            if alo > _up(1.0 - _dn(2.0 * blo)) or ahi < blo:
                continue  # disjoint from Omega = {be <= al <= 1 - 2*be}
            n += 1
            al = I(alo, ahi)
            be = I(blo, bhi)
            rest = 1 - al - be
            if rest.hi < 0.0:
                continue
            rest = I(max(0.0, rest.lo), rest.hi)
            c = rest / den
            t1 = ((1 + al) / 2 + be + c + (2 * (be + c)).sqrt()).sqrt()
            t2 = ((1 + al) / 2 + be + (2 * be).sqrt()).sqrt()
            if (t1 + t2 - 4 * RS2).hi <= bound:
                continue
            assert max(ahi - alo, bhi - blo) > 1e-13 and n < 200_000
            if ahi - alo >= bhi - blo:
                m = 0.5 * (alo + ahi)
                stack.append(((alo, m), (blo, bhi)))
                stack.append(((m, ahi), (blo, bhi)))
            else:
                m = 0.5 * (blo + bhi)
                stack.append(((alo, ahi), (blo, m)))
                stack.append(((alo, ahi), (m, bhi)))
        return n

    n5 = certify_omega(3, -0.047502)
    n6 = certify_omega(2, -0.008692)
    print(f"    PASS: Rational tangents ({t_13.hi:+.6f}, {t_12.hi:+.6f}, {t_512.hi:+.6f}) "
          f"& interval BnB ({n1+n2+n3+n4+n5+n6} boxes) certified.")

    print("[2] Certifying all closed-form constants & P_5 cubic certificate (Lemmas 2.2, 3.2, Thm 5.2)...")
    assert (-E1_I(3)).lo > 0.061609 and (-E1_I(4)).lo > 0.094734
    assert (1 / isqrt(3) - RS2).hi < -0.129756
    assert etaP_short_I(3, 3).hi < -0.032995 and etaP_short_I(3, 4).hi < -0.049904 and etaP_short_I(3, 5).hi < -0.144543
    assert etaP_short_I(4, 3).hi < -0.082690 and etaP_short_I(4, 4).hi < -0.086449 and etaP_short_I(4, 5).hi < -0.190961
    assert T5_I.hi < -0.064840 and Q_I.lo > 0.096376
    assert (E1_I(3) + T5_I).hi < -0.126450 and (E1_I(4) + T5_I).hi < -0.159574
    assert hub_excess_I(1, 0, 3, F(5, 18)).hi < -0.004900
    assert hub_excess_I(1, 0, 3, F(1, 3)).hi < 0.042951
    assert hub_excess_I(2, 0, 3, F(1, 6)).hi < 0.047477
    kappa = (-E1_I(3)) - hub_excess_I(2, 0, 3, F(1, 6))
    assert kappa.lo > 0.014132
    assert m_I(2).hi < -0.046026 and m_I(6).hi < -0.142905 and m_I(14).hi < -0.201232
    assert (2 * m_I(6)).hi < TAU_EVEN_I.lo
    assert (m_I(2) + m_I(14)).hi < TAU_EVEN_I.lo
    assert (2 * m_I(2) - 2 * Q_I).hi < TAU_EVEN_I.lo
    # Lollipop threshold for n >= 26: 2(n-1)/pi + 1 + Delta_* < 4 + (n-6)/sqrt(2)
    delta_loll = 2 * (2 * (1 / isqrt(6) - F(1, 2)) * (1 / isqrt(6) - F(1, 2)) + F(1, 3)).sqrt()
    assert delta_loll.hi < 1.183504
    slope = RS2 - 2 / PI_I
    assert slope.lo > 0.070486
    lhs26 = 25 * (2 / PI_I) + 1 + delta_loll
    rhs26 = 4 + 20 * RS2
    assert lhs26.hi < rhs26.lo
    # Path/cycle threshold for n >= 18: 2n/pi + 1 < 4 + (n-6)/sqrt(2)
    assert (18 * (2 / PI_I) + 1).hi < (4 + 12 * RS2).lo
    print(f"    PASS: All closed-form intervals verified (kappa in {kappa}, m(2) in {m_I(2)}).")


# =============================================================================
# 3. Graph builders & base finite families (n=4, S_p+K_1, lollipops)
# =============================================================================
def make_double_sun(p, q):
    n = 2 * (p + q + 1)
    A = np.zeros((n, n))
    A[0, 1] = A[1, 0] = 1.0
    i = 2
    for _ in range(p):
        A[0, i] = A[i, 0] = A[i, i + 1] = A[i + 1, i] = 1.0
        i += 2
    for _ in range(q):
        A[1, i] = A[i, 1] = A[i, i + 1] = A[i + 1, i] = 1.0
        i += 2
    return A


def make_sds(p1, p2, L):
    n = (1 + 2 * p1) + L + (1 + 2 * p2)
    A = np.zeros((n, n))
    i = 1
    for _ in range(p1):
        A[0, i] = A[i, 0] = A[i, i + 1] = A[i + 1, i] = 1.0
        i += 2
    ps = i
    A[0, ps] = A[ps, 0] = 1.0
    for j in range(L - 1):
        A[ps + j, ps + j + 1] = A[ps + j + 1, ps + j] = 1.0
    w2 = ps + L
    A[ps + L - 1, w2] = A[w2, ps + L - 1] = 1.0
    i = w2 + 1
    for _ in range(p2):
        A[w2, i] = A[i, w2] = A[i, i + 1] = A[i + 1, i] = 1.0
        i += 2
    return A, n


def make_1hub(p, s, Ls, Ms):
    n = 1 + 2 * p + s + sum(Ls) + sum(Ms)
    A = np.zeros((n, n))
    i = 1
    for _ in range(p):
        A[0, i] = A[i, 0] = A[i, i + 1] = A[i + 1, i] = 1.0
        i += 2
    for _ in range(s):
        A[0, i] = A[i, 0] = 1.0
        i += 1
    for L in Ls:
        A[0, i] = A[i, 0] = 1.0
        for k in range(L - 1):
            A[i + k, i + k + 1] = A[i + k + 1, i + k] = 1.0
        i += L
    for M in Ms:
        A[0, i] = A[i, 0] = 1.0
        for k in range(M - 1):
            A[i + k, i + k + 1] = A[i + k + 1, i + k] = 1.0
        A[i + M - 1, 0] = A[0, i + M - 1] = 1.0
        i += M
    return A, n


def section_3():
    print("[3] Interval Hoffman--Wielandt certification of n=4, S_p+K_1 (2<=p<=5), and lollipops (4<=n<=25)...")
    # Double-sun closed-form sanity cross-check against interval Hoffman--Wielandt
    for p in range(1, 6):
        for q in range(p, 6):
            iv0 = certify_RE(make_double_sun(p, q))
            a, b = F(1, p + 1), F(1, q + 1)
            ex0 = 2 * (1 + (1 + a * b - F(1, 2) * (a.sqrt() - b.sqrt()) * (a.sqrt() - b.sqrt())).sqrt()) + SQ2 * (p + q - 2)
            assert max(iv0.lo, ex0.lo) <= min(iv0.hi, ex0.hi)
            A1, _ = make_sds(p, q, 1)
            iv1 = certify_RE(A1)
            ex1 = 2 * (1 + (1 + (a + b - a * b).sqrt()).sqrt()) + SQ2 * (p + q - 2)
            assert max(iv1.lo, ex1.lo) <= min(iv1.hi, ex1.hi)

    # All 6 connected simple graphs on n = 4
    g4 = {
        "P_4": [(0, 1), (1, 2), (2, 3)],
        "K_{1,3}": [(0, 1), (0, 2), (0, 3)],
        "C_4": [(0, 1), (1, 2), (2, 3), (3, 0)],
        "Paw": [(0, 1), (1, 2), (2, 0), (0, 3)],
        "K_4-e": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)],
        "K_4": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    }
    for name, edges in g4.items():
        A = np.zeros((4, 4))
        for u, v in edges:
            A[u, v] = A[v, u] = 1.0
        if name == "P_4":
            iv = certify_RE(A)
            assert iv.lo <= 3.0 <= iv.hi
        else:
            certify_strictly_below_ref(A, 4, f"n=4:{name}")
            assert certify_RE(A).hi < (4 * RS2).lo

    # Generalized stars S_p + K_1 for 2 <= p <= 5 (Theorem 5.1, Step 1)
    for p in range(2, 6):
        A, n = make_1hub(p, 1, (), ())
        certify_strictly_below_ref(A, n, f"S_{p}+K_1")
    # Verify p >= 6 analytically: at p = 6 (beta = 1/7), 2*sqrt(1 + beta/2 + sqrt(2*beta)) - 4/sqrt(2) < TAU_EVEN
    be6 = F(1, 7)
    assert (2 * (1 + be6 / 2 + (2 * be6).sqrt()).sqrt() - 4 * RS2).hi < TAU_EVEN_I.lo

    # Lollipop graphs L_{n-1, 1} for 4 <= n <= 25 (Theorem 4.1)
    for n in range(4, 26):
        A = np.zeros((n, n))
        for i in range(n - 1):
            j = (i + 1) % (n - 1)
            A[i, j] = A[j, i] = 1.0
        A[0, n - 1] = A[n - 1, 0] = 1.0
        certify_strictly_below_ref(A, n, f"L_{{{n-1},1}}")

    # Small cycles C_n (4 <= n <= 17, Theorem 4.1) and paths P_n (7 <= n <= 17, Theorem 5.2)
    for n in range(4, 18):
        A = np.zeros((n, n))
        for i in range(n):
            j = (i + 1) % n
            A[i, j] = A[j, i] = 1.0
        certify_strictly_below_ref(A, n, f"C_{n}")
    for n in range(7, 18):
        A = np.zeros((n, n))
        for i in range(n - 1):
            A[i, i + 1] = A[i + 1, i] = 1.0
        certify_strictly_below_ref(A, n, f"P_{n}")
    print("    PASS: All 56 base/small graphs (n=4, S_p+K_1, lollipops, C_4..C_17, P_7..P_17) certified strictly < ref.")


# =============================================================================
# 4. Theorem 5.1: Complete Interval-Pruned & Interval-Certified One-Hub Audit
# =============================================================================
LIN_I = RS2 - 2 / PI_I
# For x <= pi/6: x / (6 - x^2) <= (pi/6) / (6 - pi^2/36)
X6_I = PI_I / 6
TAIL_I = X6_I / (6 - X6_I * X6_I)
assert TAIL_I.hi < 0.0915


@lru_cache(None)
def sigP_lo(L):
    """Rigorous lower bound on KF saving L/sqrt(2) - RE_cut(P_L)."""
    th = PI_I / (2 * L)
    s = isin_pos(th)
    re = (icos_unit(th) / s) if (L % 2 == 1) else (1 / s)
    return (L * RS2 - re).lo


@lru_cache(None)
def sigC_lo(M):
    """Rigorous lower bound on KF saving M/sqrt(2) - RE_cut(P_M)."""
    re = I(0.0)
    for j in range(1, M + 1):
        re = re + icos_unit((j * PI_I) / (M + 1))
    return (M * RS2 - re).lo


@lru_cache(None)
def sigP_env_lo(lo):
    hi = lo + 400
    tail = (LIN_I * (hi + 1) - TAIL_I).lo
    return min(min(sigP_lo(L) for L in range(lo, hi + 1)), tail)


@lru_cache(None)
def sigC_env_lo(lo):
    hi = lo + 400
    tail = (LIN_I * (hi + 1) + 1 - 2 / PI_I - TAIL_I).lo
    return min(min(sigC_lo(M) for M in range(lo, hi + 1)), tail)


@lru_cache(None)
def etaP_hi(d, L):
    """Rigorous upper bound on HP excess of pendant path P_L attached to degree-d hub."""
    d_eff = 3 if d == 3 else 4  # Weyl monotonicity for d >= 4 when L <= 5
    if L <= 5:
        return etaP_short_I(d_eff, L).hi
    return (E1_I(d) + T5_I - Q_I * ((L - 6) // 4)).hi


@lru_cache(None)
def etaP_env_hi(d, lo):
    return max([etaP_hi(d, L) for L in range(lo, 6)] + [etaP_hi(d, max(lo, 6))])


@lru_cache(None)
def etaC_hi(d, M):
    return (2 * E1_I(d) - Q_I * ((M - 2) // 4)).hi


@lru_cache(None)
def hub_hi(p, s, d, two_d_cw):
    return hub_excess_I(p, s, d, F(two_d_cw, 2 * d)).hi


@lru_cache(None)
def kf_delta_hi(p, s, d):
    rad = 1 - F(p, d).sqrt() + F(s, 2 * d)
    rad = I(max(0.0, rad.lo), max(0.0, rad.hi))
    return (2 * rad.sqrt()).hi


def one_hub_upper_hi(p, s, q, c, Ls, Ms, loP, loC):
    """Rigorous upper bound on RE(G) - n/sqrt(2) over all completions."""
    d = p + s + q + 2 * c
    rP, rC = q - len(Ls), c - len(Ms)
    hp = hub_hi(p, s, d, q + 2 * c)
    for L in Ls:
        hp = _up(hp + etaP_hi(d, L))
    if rP:
        hp = _up(hp + _up(rP * etaP_env_hi(d, loP)))
    for M in Ms:
        hp = _up(hp + etaC_hi(d, M))
    if rC:
        hp = _up(hp + _up(rC * etaC_hi(d, loC)))

    if p >= 1:
        sav = (s * RS2).lo
        for L in Ls:
            sav = _dn(sav + sigP_lo(L))
        if rP:
            sav = _dn(sav + _dn(rP * sigP_env_lo(loP)))
        for M in Ms:
            sav = _dn(sav + sigC_lo(M))
        if rC:
            sav = _dn(sav + _dn(rC * sigC_env_lo(loC)))
        kf = _up(_up(TAU_ODD_I.hi - sav) + kf_delta_hi(p, s, d))
        return min(hp, kf)
    return hp


def section_4():
    print("[4] Theorem 5.1: Complete interval-pruned & interval-certified one-hub audit...")
    t0 = time.time()
    sP, sC = sigP_env_lo(3), sigC_env_lo(2)
    assert sP > ((SQ2 - 1) / 2).hi and sC > (SQ2 - 1).lo - 1e-12
    # Exact algebraic cutoff for p >= 1, k >= 11:
    # SAVING(F) - ||Delta||_* > ((sqrt(2)-1)/2)*k - 2, and k >= 6 + 3*sqrt(2) = 10.2426... => k >= 11.
    assert (6 + 3 * SQ2).hi < 11.0
    assert (4 - 3 * RS2 - 11 * ((SQ2 - 1) / 2)).hi < TAU_EVEN_I.lo
    # Exact cutoff for p = 0, k >= 8: if s >= 3, Delta(B_w) < 2 - 2*sqrt(2) < TAU_EVEN;
    # if s <= 2, q + 2c >= 6 => q + c >= 3 and d_w = k >= 8 >= 4, each saving >= 0.082690.
    assert (2 - 2 * SQ2).hi < TAU_EVEN_I.lo
    assert _up(3 * max(etaP_env_hi(4, 3), etaC_hi(4, 2))) < TAU_EVEN_I.lo

    checked = 0
    families = 0
    pmax_seen = 0

    def leaf(p, s, Ls, Ms):
        nonlocal checked
        q_loc, c_loc = len(Ls), len(Ms)
        A, n = make_1hub(p, s, Ls, Ms)
        if n <= 4:
            return  # all n=4 connected graphs already certified in Section [3]
        if (p, s, tuple(Ls), tuple(Ms)) == (2, 0, (3,), ()):
            # Unique even-order equality case T(2,2,3) == DS_{1,2} (n = 8)
            iv = certify_RE(A)
            rf = ref_I(8)
            assert max(iv.lo, rf.lo) <= min(iv.hi, rf.hi)
            return
        if q_loc == 0 and c_loc == 0:
            return
        ub = one_hub_upper_hi(p, s, q_loc, c_loc, Ls, Ms, 3, 2)
        target_lo = (ref_I(n) - n * RS2).lo
        if ub < target_lo:
            return
        certify_strictly_below_ref(A, n, f"1hub(p={p},s={s},L={list(Ls)},M={list(Ms)})")
        checked += 1

    def rec(p, s, q, c, Ls, Ms):
        loP = Ls[-1] if Ls else 3
        loC = Ms[-1] if Ms else 2
        if one_hub_upper_hi(p, s, q, c, Ls, Ms, loP, loC) < TAU_EVEN_I.lo:
            return
        if len(Ls) == q and len(Ms) == c:
            leaf(p, s, Ls, Ms)
            return
        if len(Ls) < q:
            x = loP
            while True:
                if one_hub_upper_hi(p, s, q, c, Ls, Ms, x, loC) < TAU_EVEN_I.lo:
                    break
                rec(p, s, q, c, Ls + [x], Ms)
                x += 1
                assert x < 10_000
        else:
            x = loC
            while True:
                if one_hub_upper_hi(p, s, q, c, Ls, Ms, loP, x) < TAU_EVEN_I.lo:
                    break
                rec(p, s, q, c, Ls, Ms + [x])
                x += 1
                assert x < 10_000

    for k in range(1, 11):
        for s in range(0, k + 1):
            for q in range(0, k - s + 1):
                if (k - s - q) % 2 != 0:
                    continue
                c = (k - s - q) // 2
                if q == 0 and c == 0:
                    continue
                families += 1
                p = 0
                while True:
                    d = p + k
                    if p >= 1:
                        sav_min = _dn(_dn((s * RS2).lo + _dn(q * sP)) + _dn(c * sC))
                        kf_cap = _up(_up(TAU_ODD_I.hi - sav_min) + kf_delta_hi(p, s, d))
                        if kf_cap < TAU_EVEN_I.lo:
                            pmax_seen = max(pmax_seen, p)
                            break
                    if d >= 3:
                        rec(p, s, q, c, [], [])
                    p += 1
                    assert p < 100_000

    print(f"    PASS: {families} (s,q,c) families audited (max p-cap = {pmax_seen}); "
          f"{checked} residual 1-hub graphs certified via interval Hoffman--Wielandt ({time.time()-t0:.2f}s).")


# =============================================================================
# 5. Theorem 5.2: Subdivided Double Suns & Corollary 3.4(b): Chemical Graphs
# =============================================================================
def section_5_and_6():
    print("[5] Theorem 5.2: Complete interval audit of 80 residual subdivided double suns...")
    cnt = 0
    for p1 in range(2, 6):
        for p2 in range(p1, 14):
            for L in range(2, 10):
                ub = (m_I(p1) + m_I(p2) - Q_I * ((L - 2) // 4)).hi
                if ub < TAU_EVEN_I.lo:
                    continue
                A, n = make_sds(p1, p2, L)
                certify_strictly_below_ref(A, n, f"DS_{{{p1},{p2}}}^({L})")
                cnt += 1
    print(f"    PASS: {cnt} residual subdivided double suns certified strictly < ref.")

    print("[6] Corollary 3.4(b): Interval audit of all 46 chemical hub types (Delta <= 4)...")
    max_ratio_hi = 0.0
    n_types = 0
    worst_cfg = None
    for d in (3, 4):
        for p in range(0, d):
            for s in range(0, d - p):
                k = d - p - s
                if k < 1:
                    continue
                for r in range(0, k + 1):
                    n_types += 1
                    cw = (F(r, 2) + F(k - r, 3)) / d
                    raw = hub_excess_I(p, s, d, cw)
                    if d == 3:
                        recv = I(0.061609) if (k == 1 and r == 1) else r * I(0.032995)
                    else:
                        recv = r * I(0.061609)
                    D = -(raw - recv)
                    assert D.lo >= 0.014132, (d, p, s, k, r, D)
                    verts = F(1 + 2 * p + s) + (F(5, 2) if (k == 1 and r == 1) else F(4 * r))
                    rat = verts / D
                    if rat.hi > max_ratio_hi:
                        max_ratio_hi = rat.hi
                        worst_cfg = (d, p, s, k, r)

    # Self-financing ratios of extra vertices on long paths/ears
    r_int_ear = (4 / Q_I).hi                                     # internal L>=6 or cycle-ear M>=9
    r_pend_ge6 = (5 / (-T5_I)).hi                                # pendant L>=6 (worst at L=9: 5 / |T5|)
    r_pend_5_d3 = (1 / (-etaP_short_I(3, 5) - I(0.032995))).hi   # pendant L=5 at d=3
    r_pend_5_d4 = (1 / (-etaP_short_I(4, 5) - I(0.061609))).hi   # pendant L=5 at d=4
    overall_ratio_hi = max(max_ratio_hi, r_int_ear, r_pend_ge6, r_pend_5_d3, r_pend_5_d4)
    N0 = math.floor(_up((-TAU_EVEN_I).hi * overall_ratio_hi)) + 1
    assert n_types == 46 and overall_ratio_hi == max_ratio_hi and N0 <= 130
    print(f"    PASS: {n_types} hub types certified; max vertex/deficit <= {overall_ratio_hi:.2f} at {worst_cfg} => n >= {N0} (<= 130).")


# =============================================================================
# 6. Empirical randomized stress test (supplementary sanity check)
# =============================================================================
def section_7():
    print("[7] Supplementary 5,000-graph randomized stress test for RE(G) < n/sqrt(2)...")
    rng = random.Random(2026)
    s2 = math.sqrt(2.0)
    for trial in range(5000):
        n = rng.randint(5, 30)
        A = np.zeros((n, n))
        for i in range(1, n):
            par = rng.randrange(0, i)
            A[i, par] = A[par, i] = 1.0
        if trial % 4 == 1:
            for _ in range(rng.randint(1, 3)):
                u, v = rng.sample(range(n), 2)
                A[u, v] = A[v, u] = 1.0
        elif trial % 4 == 2:
            for _ in range(rng.randint(1, 2 * n)):
                u, v = rng.sample(range(n), 2)
                A[u, v] = A[v, u] = 1.0
        elif trial % 4 == 3:
            h = rng.randint(2, max(2, n // 3))
            A = np.zeros((n, n))
            for i in range(1, h):
                par = rng.randrange(0, i)
                A[i, par] = A[par, i] = 1.0
            idx = h
            while idx + 1 < n:
                hub = rng.randrange(0, h)
                A[hub, idx] = A[idx, hub] = A[idx, idx + 1] = A[idx + 1, idx] = 1.0
                idx += 2
            if idx < n:
                hub = rng.randrange(0, idx)
                A[hub, idx] = A[idx, hub] = 1.0
        d = A.sum(1)
        isd = 1.0 / np.sqrt(d)
        re = float(np.sum(np.abs(np.linalg.eigvalsh(A * np.outer(isd, isd)))))
        assert re < n / s2
    print("    PASS: 5,000/5,000 randomized connected graphs satisfy RE(G) < n/sqrt(2).")


def main():
    t0 = time.time()
    print("=" * 78)
    print("INTERVAL-CERTIFIED REPRODUCIBLE AUDIT FOR RANDIC ENERGY PAPER")
    print("=" * 78)
    section_1_and_2()
    section_3()
    section_4()
    section_5_and_6()
    section_7()
    min_margin, _, min_label = min(CERTIFIED_GRAPHS, key=lambda x: x[0])
    max_width = max(w for _, w, _ in CERTIFIED_GRAPHS)
    print("=" * 78)
    print(f"ALL RIGOROUS CERTIFICATES PASSED! Strictly-below-ref certified graphs: {len(CERTIFIED_GRAPHS)} (+ P_4 & T(2,2,3) equality)")
    print(f"Smallest certified gap (ref.lo - RE.hi) = +{min_margin:.6f} at {min_label}")
    print(f"Maximum Hoffman--Wielandt interval width = {max_width:.2e}; total runtime = {time.time()-t0:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
