"""Checks for the inverse-threshold draft. Run with Python 3 and mpmath.
These verify identities on particular inputs. No global search is performed.
"""
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 40
phi = mp.npdf
Phi = mp.ncdf
exp = mp.exp
c = phi(0)


def close(tag, x, y, tol="1e-25"):
    err = abs(x-y)
    if err > mp.mpf(tol):
        raise AssertionError((tag, x, y, err))
    print(f"{tag:<50} |difference| = {mp.nstr(err, 5)}")


def layers(pieces, u, du):
    """Moments from inverse thresholds. Values at piece endpoints do not matter."""
    return u(pieces[0][0]) + sum(
        mp.quad(lambda t: du(t) * Phi(-b(t)), [l, r]) for l, r, b in pieces
    )


def cross(pieces):
    return sum(mp.quad(lambda t: phi(b(t)), [l, r]) for l, r, b in pieces)


def kernel_moments(pieces, z):
    def k(t):
        return exp(-(z-t)**2/2)
    p = layers(pieces, k, lambda t: (z-t)*k(t))
    m = layers(pieces, lambda t: t*k(t), lambda t: (1+t*(z-t))*k(t))
    return p, m


def clipped_linear():
    # Y=clip(a S, -r, r). Direct integration includes the two endpoint atoms.
    a, r = mp.mpf("1.375"), mp.mpf("2.25")
    h = r/a
    pieces = [(-r, r, lambda t: t/a)]
    direct = lambda u: (mp.quad(lambda s: u(a*s)*phi(s), [-h, h])
                        + (u(-r)+u(r))*Phi(-h))
    close("clipped affine / cross moment", cross(pieces),
          a*mp.quad(lambda s: s*s*phi(s), [-h, h]) + 2*r*phi(h))
    close("clipped affine / second moment", layers(pieces, lambda t: t*t, lambda t: 2*t),
          direct(lambda t: t*t))
    for z in map(mp.mpf, ["-3.25", "0.25", "4.5"]):
        p, m = kernel_moments(pieces, z)
        k = lambda t: exp(-(z-t)**2/2)
        close(f"clipped affine / kernel at {z}", p, direct(k))
        close(f"clipped affine / posterior at {z}", m/p, direct(lambda t: t*k(t))/direct(k))


def two_points():
    r = mp.mpf("1.25")
    pieces = [(-r, r, lambda t: 0)]
    close("two-point / cross moment", cross(pieces), r*mp.sqrt(2/mp.pi))
    close("two-point / second moment", layers(pieces, lambda t: t*t, lambda t: 2*t), r*r)
    for z in map(mp.mpf, ["-2.75", "0", "2"]):
        p, m = kernel_moments(pieces, z)
        close(f"two-point / posterior at {z}", m/p, r*mp.tanh(r*z))
    # Independent evaluation of squared posterior and conditional variance.
    def ratio(z):
        k1, k2 = exp(-(z-r)**2/2), exp(-(z+r)**2/2)
        return r*r*(k1-k2)**2/(2*(k1+k2))
    risk = r*r - 2*c*mp.quad(ratio, [0, 1, 4, mp.inf])
    by_variance = 2*r*r*exp(-r*r/2)*mp.quad(lambda z: phi(z)/mp.cosh(r*z), [0, mp.inf])
    close("two-point / MMSE", risk, by_variance)


def mixed():
    # A jump in b (atom in Y) and a flat stretch of b (gap in Y).
    # Y=clip(S,-2,2) for S<0, Y=0 on [0,1], Y=clip(S,1,2) for S>1.
    pieces = [(-2, 0, lambda t: t), (0, 1, lambda t: 1), (1, 2, lambda t: t)]
    def direct(u):
        return ((u(-2)+u(2))*Phi(-2) + (Phi(1)-Phi(0))*u(0)
                + sum(mp.quad(lambda s: u(s)*phi(s), J) for J in [[-2, 0], [1, 2]]))
    for power in [1, 2, 5]:
        u = lambda t: t**power
        close(f"mixed / moment {power}", layers(pieces, u, lambda t: power*t**(power-1)), direct(u))
    close("mixed / cross moment", cross(pieces),
          4*phi(2) + sum(mp.quad(lambda s: s*s*phi(s), J) for J in [[-2, 0], [1, 2]]))
    # One-dimensional layer identity against clip(S, -2, 2).
    close("mixed / L1 distance", mp.quad(lambda t: Phi(1)-Phi(t), [0, 1]),
          mp.quad(lambda s: s*phi(s), [0, 1]))


def rational_quotient():
    # Reduced orders and domain just for this check. Exact Fraction arithmetic
    # with the two-point input +/- 1/2 on z in [0, 1/32]. No search constants.
    def add(a, b):
        out = [F(0)] * max(len(a), len(b))
        for v in (a, b):
            for i, x in enumerate(v):
                out[i] += x
        return out

    def scale(a, s):
        return [x*s for x in a]

    def mul(a, b):
        out = [F(0)] * (len(a)+len(b)-1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        out[i+j] += x*y
        return out

    def kernel(y):
        v = [-y*y/2, y, F(-1, 2)]
        out, term = [F(1)], [F(1)]
        for j in range(1, 13):
            term = scale(mul(term, v), F(1, j))
            out = add(out, term)
        return out

    r, h = F(1, 2), F(1, 32)
    e, f = kernel(r), kernel(-r)
    p = scale(add(e, f), F(1, 2))
    m = scale(add(e, scale(f, -1)), r/2)
    d = p[0]
    v = add([F(1)], scale(p, -1/d))
    series = [F(1)]
    for _ in range(7):
        series = add([F(1)], mul(series, v))
    poly = scale(mul(mul(m, m), series), 1/d)
    exact = sum(x*h**(j+1)/(j+1) for j, x in enumerate(poly))
    def integrand(z):
        left, right = exp(-(z-mp.mpf("0.5"))**2/2), exp(-(z+mp.mpf("0.5"))**2/2)
        return (left-right)**2/(8*(left+right))
    close("exact rational integral / direct quadrature",
          mp.mpf(exact.numerator)/exact.denominator, mp.quad(integrand, [0, mp.mpf(1)/32]), "1e-23")


def path_test():
    # A lexicographically earlier branch survives for a long but finite time.
    # Another branch splits into two infinitely extendible alternatives.
    def endword(depth):
        choices = []
        if depth <= 24:
            choices.append((0,)*depth)
        for j in [0, 1]:
            choices.append((1,) + (j,)*(depth-1))
        return min(choices)
    assert endword(24)[0] == 0 and endword(25)[0] == 1
    assert all(endword(m)[:25] == endword(25) for m in range(25, 51))
    print("delayed prefix change at depth 25                  passed")


if __name__ == "__main__":
    clipped_linear()
    two_points()
    mixed()
    rational_quotient()
    path_test()
    print("All example checks passed.")
