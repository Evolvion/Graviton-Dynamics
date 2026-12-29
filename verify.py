#!/usr/bin/env python3
"""Paper I checks. Python 3.10+, standard library only. See README for scope."""
from decimal import Decimal as D, localcontext, getcontext, ROUND_CEILING
from fractions import Fraction as F
from math import cos, sin, radians, sqrt, pi
from itertools import product
from functools import lru_cache


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def eigvals(matrix, tol):
    """Jacobi diagonalization of a small real symmetric matrix, in input precision."""
    a = [row[:] for row in matrix]
    n = len(a)
    if n == 1:
        return [a[0][0]]
    for _ in range(60*n*n):
        off, i, j = max((abs(a[i][j]), i, j) for i in range(n) for j in range(i))
        if off <= tol * max(1, max(abs(a[k][k]) for k in range(n))):
            return sorted(a[k][k] for k in range(n))
        root = D.sqrt if isinstance(off, D) else sqrt
        tau = (a[j][j]-a[i][i])/(2*a[i][j])
        t = (1 if tau >= 0 else -1)/(abs(tau)+root(1+tau*tau))
        c = 1/root(1+t*t)
        s = t*c
        a[i][i] -= t*a[i][j]
        a[j][j] += t*a[i][j]
        a[i][j] = a[j][i] = 0
        for k in range(n):
            if k not in (i, j):
                u, v = a[k][i], a[k][j]
                a[i][k] = a[k][i] = c*u-s*v
                a[j][k] = a[k][j] = s*u+c*v
    raise ArithmeticError("Jacobi iteration failed to converge")


def spectrum(c, b):
    """Cholesky reduction of C v = lambda B v using triangular solves."""
    n = len(b)
    l = [[D(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            t = b[i][j]-sum(l[i][k]*l[j][k] for k in range(j))
            l[i][j] = t.sqrt() if j == i else t/l[j][j]

    def solve(a):
        y = []
        for i in range(n):
            y.append([(a[i][j]-sum(l[i][k]*y[k][j] for k in range(i)))/l[i][i]
                      for j in range(n)])
        return y

    reduced = solve(list(zip(*solve(c))))
    return eigvals(reduced, D(10)**(12-getcontext().prec))


def legendre_derivatives(ell, c):
    """Differentiate the three-term recurrence up to fourth order."""
    prev, p = [D(0)]*5, [D(1)]+[D(0)]*4
    for j in range(ell):
        prev, p = p, [((2*j+1)*(c*p[k]+k*p[k-1])-j*prev[k])/(j+1) for k in range(5)]
    return p


def angular(ell, c):
    # Contract two trace-free tangent Hessians of P_l(n.m). The second
    # derivative of a unit direction itself is pure trace and drops out.
    _, _, p2, p3, p4 = legendre_derivatives(ell, c)
    d = 1-c*c
    return (p4*d*d-4*p3*c*d+2*p2*(1+c*c), -4*p3*d+4*p2*c)


def bessel(ell, k, terms):
    """(power of r, coefficient) in j_l(kr)."""
    t = k**ell
    for j in range(1, 2*ell+2, 2):
        t /= j
    for j in range(terms):
        yield ell+2*j, t
        t *= -k*k/(2*(j+1)*(2*ell+2*j+3))


def surface(k, h, c, pol, sine, terms):
    """C/pi for two real unit tidal profiles. Use j_2(|w|)/|w|^2 at zero too."""
    trace = (1+c*c, 2*c)[pol]
    mixed = -(1-c*c)*(c, D(1))[pol]

    def transform(sign):
        w2 = k*k+h*h+2*sign*k*h*c
        contraction = sign*k*h*mixed-w2*trace/3
        t = series = D(1)/15
        for j in range(terms-1):
            t *= -w2/(2*(j+1)*(2*j+7))
            series += t
        return -12*series*contraction
    return (transform(-1)+(-1 if sine else 1)*transform(1))/2


def kernels(freq, cutoff, terms):
    """Precompute the four radial products for each pair, in units R = 1."""
    @lru_cache(None)
    def moment(p):
        return D(1)/((p+1)*(p+3))  # integral N r^p
    @lru_cache(None)
    def power(p):
        return D(1)/(p+1)

    data = {}
    for ell in range(2, cutoff+1):
        L = ell*(ell+1)
        lam = L*(L-2)
        same, crossed = angular(ell, D(1)), angular(ell, D('0.5'))
        check(same == (lam//2,)*2, "angular normalization")
        profiles = [list(bessel(ell, k, terms)) for k in freq]
        for i, left in enumerate(profiles):
            for j in range(i+1):
                # c or b, its time derivative in the other channel, z and q
                mass = time = z = q = D(0)
                for p, a in left:
                    for r, b in profiles[j]:
                        d = p+r
                        ab = a*b
                        mass += ab*((p*r+L)*moment(d)+power(d+2))
                        time += ab*moment(d+2)
                        z += ab*power(d+2)
                        q += ab*power(d+4)/((ell+p+3)*(ell+r+3))
                kh = freq[i]*freq[j]
                norm = (2*ell+1)/(lam*kh*kh)
                data[ell, i, j] = (same, crossed, norm*mass, norm*time*kh,
                                    norm*z, norm*q*kh)
    return data


def table_row(n, cutoff, terms):
    freq = [D(1)] if n == 1 else [D('0.9')+D(i)/(5*(n-1)) for i in range(n)]
    data = kernels(freq, cutoff, terms)
    maximum = gplus_inv = gminus_inv = D(0)
    for sine, pol, exchange in product((0, 1), (0, 1), (-1, 1)):
        S, D0, C = ([[D(0)]*n for _ in range(n)] for _ in range(3))
        for i in range(n):
            for j in range(i+1):
                s = gap = D(0)
                for ell in range(2, cutoff+1):
                    same, cross, mass, time, z, q = data[ell, i, j]
                    # curl exchanges the two polarizations and the spatial parity.
                    direct = ell % 2 == sine
                    p = pol if direct else 1-pol
                    factor = same[p]+exchange*cross[p]
                    s += factor*(mass if direct else time)
                    gap += factor*(z if direct else q)
                def entry(c):
                    return surface(freq[i], freq[j], c, pol, sine, terms)
                S[i][j] = S[j][i] = s
                D0[i][j] = D0[j][i] = s+gap
                C[i][j] = C[j][i] = entry(D(1))+exchange*entry(D('0.5'))
        electric = spectrum(C, S)
        magnetic = [-v for v in spectrum(C, D0)]
        if max(map(abs, electric)) > maximum:
            maximum = max(map(abs, electric))
            ev = eigvals(S, D(10)**(8-getcontext().prec))
            condition = ev[-1]/ev[0]
        gplus_inv = max(gplus_inv, -min(electric+magnetic))
        gminus_inv = max(gminus_inv, max(electric+magnetic))
    return maximum, 4/(3*maximum), 1/gplus_inv, 1/gminus_inv, condition


def table():
    # Compare against the displayed results only after diagonalizing each block.
    expected = [
        ('4632.85', '2.88e-4', '2.1585e-4', '2.5125e-4'),
        ('94149.29', '1.42e-5', '1.0621e-5', '1.1507e-5'),
        ('615253.58', '2.17e-6', '1.6253e-6', '1.7227e-6'),
        ('3121664.46', '4.28e-7', '3.2034e-7', '3.3237e-7')]
    for prec, cutoff, terms in ((60, 18, 17), (80, 26, 24)):
        with localcontext() as ctx:
            ctx.prec = prec
            print(f"Table I | digits {prec}, ell <= {cutoff}, terms {terms}")
            print("n           c_n       4/(3c_n)           g+           g-       cond(S)")
            for n, targets in enumerate(expected, 1):
                *numbers, cond = table_row(n, cutoff, terms)
                print(f"{n} {numbers[0]:13.5f}", *(f"{v:13.6e}" for v in numbers[1:]), f"{cond:12.3e}")
                for j, (v, target) in enumerate(zip(numbers, map(D, targets))):
                    mode = ROUND_CEILING if j == 1 else ctx.rounding
                    check(v.quantize(target, rounding=mode) == target, f"row {n}, column {j}: {v}")
                if n == 4:
                    check(D('6.5e17') < cond < D('7.5e17'), "extremizing block condition")


class Poly:
    """Sparse rational polynomials. A monomial is a sorted tuple of variable names."""
    def __init__(self, value):
        if isinstance(value, dict):
            self.terms = {key: v for key, v in value.items() if v}
        elif isinstance(value, str):
            self.terms = {(value,): F(1)}
        else:
            self.terms = {(): F(value)} if value else {}

    def __add__(self, other):
        result = self.terms.copy()
        for key, v in as_poly(other).terms.items():
            result[key] = result.get(key, 0)+v
        return Poly(result)

    __radd__ = __add__

    def __mul__(self, other):
        result = {}
        for a, va in self.terms.items():
            for b, vb in as_poly(other).terms.items():
                key = tuple(sorted(a+b))
                result[key] = result.get(key, 0)+va*vb
        return Poly(result)

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out *= self
        return out

    def diff(self, variable):
        return Poly({m[:m.index(variable)]+m[m.index(variable)+1:]: m.count(variable)*v
                     for m, v in self.terms.items() if variable in m})


def as_poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def equal(lhs, rhs, label):
    diff = as_poly(lhs-rhs).terms
    check(not diff, f"{label}: residual {diff}")


def radial():
    # D = r d/dr. In the electric channel j = J/r, C = D c, v = r dot b.
    ell, c, C, j, v = map(Poly, "lcCjv")
    L = ell*(ell+1)
    lam = L*(L-2)
    shear = (C+c-L*j*F(1, 2))**2+v*v
    bracket = c*c-L*(j*c+j*j*F(1, 2))
    equal(shear-lam*j*j*F(1, 4)-C*C-L*c*c-v*v,
          bracket+bracket.diff("c")*C+bracket.diff("j")*(c-j), "electric")
    # Magnetic channel with h = D p, Z = D z, p = (D+3)k.
    k, p, h, z, Z = map(Poly, "kphzZ")
    norm = F(3, 4)*lam*k*k+(L-2)*(p*p+z*z)+(h+3*p-L*k*F(1, 2))**2+(Z+3*z)**2
    magnetic = (Z+z)**2+L*z*z+(h+2*p-L*k)**2
    f = p*p+L*k*p+L*k*k*F(1, 2)+2*z*z
    df = f.diff("p")*h+f.diff("k")*(p-3*k)+f.diff("z")*Z
    equal(norm-magnetic, df+3*f, "magnetic")
    q = p-(ell+1)*k
    equal(f-z*z-q*q-z*z, (ell+1)*(ell+2)*F(1, 2)*(2*k*(p-3*k)+5*k*k),
          "boundary square")
    equal((Z+(ell+3)*z)**2-(Z-ell*z)**2, (2*ell+3)*(2*z*Z+3*z*z), "sharp q")
    equal((Z+z)**2+L*z*z-(Z+(1-ell)*z)**2, ell*(2*z*Z+3*z*z), "sharp z")
    print("Exact radial identities | electric, magnetic, boundary square, sharp factors")


def static_source():
    """Differentiate actual harmonic Hessians before using the radial reduction."""
    axes = "xyz"
    x, y, z = map(Poly, axes)

    def harmonic(a, b, degree):
        re, im = Poly(1), Poly(0)
        for _ in range(degree):
            re, im = a*re-b*im, b*re+a*im
        return re

    def laplacian(f):
        return sum(f.diff(i).diff(i) for i in axes)

    def double_div(t):
        return sum(t(i, j).diff(i).diff(j) for i in axes for j in axes)

    for degree in range(2, 8):
        # A non-axisymmetric superposition tests cross terms as well as squares.
        f = harmonic(x, y, degree)+2*harmonic(z, x, degree)
        equal(laplacian(f), 0, "harmonicity")
        T = {(i, j): f.diff(i).diff(j) for i in axes for j in axes}
        H = sum(v*v for v in T.values())

        def square_tf(i, j):
            return sum(T[i, k]*T[k, j] for k in axes)-(F(1, 3)*H if i == j else 0)

        def derivatives(i, j):
            return sum(v.diff(i)*v.diff(j) for v in T.values())

        dh = laplacian(H)
        # M_beta = -2 div div X, X = -6 (T^2)^TF. The metric terms
        # are DG[A]_00 = (div div A - Laplacian tr A)/2.
        equal(12*double_div(square_tf), 2*dh, "cubic source")
        equal(4*(double_div(lambda i, j: H if i == j else Poly(0))-laplacian(3*H)),
              -8*dh, "algebraic metric source")
        trace = sum(derivatives(i, i) for i in axes)
        equal(4*(double_div(derivatives)-laplacian(trace)),
              -laplacian(dh), "derivative metric source")

        def extra(i, j):
            return 4*derivatives(i, j)-(trace if i == j else Poly(0))

        equal(4*(double_div(extra)-laplacian(sum(extra(i, i) for i in axes))),
              0, "U1 gives zero on static data")
    print("Exact static source | Cartesian harmonic Hessians, degrees 2 to 7")


def static():
    # At R=1, cancel the positive denominators in S, I_1 and I_2.
    l = Poly("l")
    L = l*(l+1)
    norm = l*(l-1)
    amp = 4*(l-2)*(l+2)*(2*l+1)*(2*l+3)
    # Integrate the two scalar channels before simplifying.
    equal(norm**2*(l*l+L+2*l+1)*(l+2), L*(L-2)*(2*l+1)*norm, "entropy")
    H = norm*(2*l-1)*(2*l+1)
    d = 2*l-4
    i1 = 2*norm*(l-2)*(2*l+1)
    i2 = 2*(l-3)*(2*l-1)*i1
    equal(H*d*(d+1), i1*(d+1)*(d+3), "weighted Laplacian")
    equal(H*d*(d+1)*(d-2)*(d-1), i2*(d-1)*(d+1), "weighted bi-Laplacian")
    equal(2*i1*(l+2)*(2*l+3), amp*norm, "static ratio")
    # Independently integrate H for Re[(x+iy)^l], normalized by its sphere norm.
    # Average of sin^(2j) over S^2 is (2j)/(2j+1) times the previous average.
    def moment(j):
        a = F(1)
        for k in range(1, j+1):
            a *= F(2*k, 2*k+1)
        return a
    for degree in range(2, 33):
        n = degree*(degree-1)
        h = 4*n*n*moment(degree-2)/moment(degree)
        check(h == n*(2*degree-1)*(2*degree+1), "sectoral Hessian")
        A = 4*(degree-2)*(degree+2)*(2*degree+1)*(2*degree+3)
        if degree in (2, 3, 22):
            check(A == {2: 0, 3: 1260, 22: 4060800}[degree], "amplification")
    # Tangent half-angle coordinates put the angular variation on a circle.
    x, y, s, t = map(Poly, "xyst")
    a, b = 1-t*t, 2*t
    equal(((x-s)*a+y*b)**2+(y*a-(x-s)*b)**2,
          ((x-s)**2+y*y)*(1+t*t)**2, "angular disk")
    print("Exact static identities | both derivative orders, angular disk, degrees 2 to 32")


def fixed_tests():
    """Derive the four normalized rows and the relation on the raw gaps."""
    rows = []
    design = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    for tau, sigma, sign in design:
        k, other = 1-F(sigma, 2), 1+F(sigma, 2)
        row = (0, -other, k*other, 0) if tau == 1 else (4, k, k*other, 4*other)
        rows.append(tuple(4*sign*v for v in row))
        # sqrt(2) cos(sigma*pi/2 - pi/4) = sigma. The fifth field
        # multiplies helicity tau by -tau. Check each weight separately.
        check(sign-tau*sigma == 0, "raw five-test relation")
    check(rows == [(0, -6, 3, 0), (0, 2, -3, 0), (-16, -2, -3, -24),
                   (16, 6, 3, 8)], "normalized rows")
    check([sum(col) for col in zip(*rows)] == [0, 0, 0, -16], "row sum")
    witness = (2, -1, -1, -2)
    check([sum(x*y for x, y in zip(row, witness)) for row in rows] == [3, 1, 21, 7],
          "four-test counterexample")

    def det(a):
        if not a:
            return 1
        return sum((-1)**j*t*det([v[:j]+v[j+1:] for v in a[1:]])
                   for j, t in enumerate(a[0]))

    check(det([row[:3] for row in rows[:3]]) == -192, "per-factor minor")
    check(det(rows) == 3072, "total-degree determinant")
    print("Fixed tests | minor -192, determinant 3072, witness, fifth gap")
    return rows


def cartesian_checks(rows):
    """Independent evaluations in R = omega = 1 units, omitting 4 pi."""
    def dot(v, w):
        return sum(a*b for a, b in zip(v, w))

    def scale(a, v):
        return tuple(a*x for x in v)

    def add(v, w):
        return tuple(x+y for x, y in zip(v, w))

    def outer(v, w):
        return tuple(a*b for a in v for b in w)

    def matvec(a, v):
        return tuple(dot(a[i:i+3], v) for i in (0, 3, 6))

    def weight(k2):
        k = sqrt(k2)
        return ((3/k2-1)*sin(k)/k-3*cos(k)/k2)/k2

    def wave(p, tensor, angle):
        # The two Fourier coefficients of the electric field on a static slice.
        e = scale(dot(p, p)*(cos(angle)+1j*sin(angle))/4, tensor)
        return [(p, e), (scale(-1, p), tuple(x.conjugate() for x in e))]

    def source(f, g):
        # Direct M_00 from X and the spatial metric shift, in (beta,a,b,xi).
        # The first wave has B = 0 and dot E = 0. Only E and dot B = curl E
        # of the other wave enter, so use its dual for the odd component.
        out = (0,)*4
        for (p, e), (q, d) in product(f, g):
            k = add(p, q)
            k2 = dot(k, k)
            if not k2:
                continue
            c = dot(e, d)
            cubic = -12*(dot(matvec(e, k), matvec(d, k))-k2*c/3)
            grad = 4*(dot(k, p)*dot(k, q)-k2*dot(p, q))*c
            curls = dot(p, q)*c-dot(matvec(e, q), matvec(d, p))
            extra = 4*grad+8*k2*(dot(p, q)*c+curls)
            out = add(out, scale(weight(k2)/4, (cubic, 8*k2*c, grad, extra)))
        check(max(abs(z.imag) for z in out) < 1e-12, "real integrated source")
        return tuple(z.real for z in out)

    x, y, z = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    u = wave(z, add(outer(x, y), outer(y, x)), pi/4)
    right = []
    for nu in (1, 2):
        v = wave(scale(nu, x), add(outer(y, z), outer(z, y)), pi/4)
        K = 3*nu**3*weight(1+nu**2)/4
        row = scale(2/K, source(u, v))
        target = (1, 0, 0, 2*(1+nu**2)/3)
        check(max(abs(a-b) for a, b in zip(row, target)) < 1e-12, "right angle")
        right.append(row)
    combined = add(scale(5/3, right[0]), scale(-2/3, right[1]))
    check(max(abs(a-b) for a, b in zip(combined, (1, 0, 0, 0))) < 1e-12,
          "two-frequency cancellation")

    q = (sqrt(3)/2, 0, 0.5)

    def circular(p, tau, phase, sign=1):
        m = (p[2], 1j*tau, -p[0])
        return wave(p, scale(sign/2, outer(m, m)), phase)

    fields = [circular(z, 1, pi/4)+circular(q, tau, a*pi/4, s)
              for tau, a, s in ((1, -1, 1), (1, 1, -1), (-1, -1, -1), (-1, 1, 1))]
    fields.append(circular(z, 1, pi/2)+circular(q, -1, -pi/4)+circular(q, 1, -pi/4, -1))
    gaps = [source(h, h) for h in fields]
    check(all(abs(sum(col[:4])+sqrt(2)*col[4]) < 1e-12 for col in zip(*gaps)),
          "Cartesian fifth gap")
    scales = [weight(3)/4, 9*weight(1)/4, 9*weight(3)/4, weight(1)/4]
    def coefficients(beta, a, b, xi):
        return ((4*beta+a)/3, (2*beta-a)/3, 2*b, xi)

    for gap, factor, row in zip(gaps, scales, rows):
        actual = scale(32/factor, coefficients(*gap))
        check(max(abs(v-w) for v, w in zip(actual, row)) < 1e-11, "Cartesian row")
    print("Cartesian standing waves | two-frequency cancellation and all five fields")

    # A traveling wave has B = -n cross E on the first tensor index.
    def magnetic(n, e):
        return (scale(n[2], e[3:6])+add(scale(n[0], e[6:]), scale(-n[2], e[:3]))
                +scale(-n[0], e[3:6]))

    def oblique(degrees):
        n = (sin(radians(degrees)), 0, cos(radians(degrees)))
        measured = []
        for tau, alpha, delta in product((1, -1), (0, pi/2), (0, pi/2)):
            f = circular(z, 1, alpha)
            g = circular(n, tau, delta)
            dual = [(p, magnetic(n, e)) for p, e in g]
            even, odd = (coefficients(*source(f, h)) for h in (g, dual))
            measured.append(tuple(v for pair in zip(even, odd) for v in pair))
        return measured

    return oblique


def crossing(degrees, full, direct):
    # Real and imaginary parts of (U0, V0, V1, U1), with U1 omitted for d <= 4.
    # Common scale 4 pi / 16 omitted. Set R = omega = 1.
    c = 0 if degrees == 90 else cos(radians(degrees))

    phases = [(1, 1), (1, 1j), (-1, 1)]
    if full:
        phases.append((-1, 1j))

    def readings(u, v, b, t=0):
        out = []
        for tau, phase in phases:
            total = 0j
            for sigma in (1, -1):
                x, y = 1-sigma*c, 1+sigma*c
                w = sqrt(2*y)
                weight = ((3/w**2-1)*sin(w)/w-3*cos(w)/w**2)/w**2
                if tau == 1:
                    symbol = -x*x*y*(v-x*b)
                else:
                    symbol = y*y*(4*(u+y*t)+x*(v+y*b)).conjugate()
                total += phase**sigma*weight*symbol
            out.extend((total.real, -total.imag))
        return out
    n = len(phases)
    columns = [readings(*(a if j == i else 0 for j in range(n)))
               for i in range(n) for a in (1, 1j)]
    # The six-reading design is the leading 6-by-6 submatrix.
    # The quadratures contain a factor 16 relative to the signed responses.
    error = max(abs(v-16*direct[i][j]) for j, col in enumerate(columns)
                for i, v in enumerate(col))
    check(error < 1e-12, "all phase readings against the Cartesian source")
    gram = [[sum(x*y for x, y in zip(left, right)) for left in columns] for right in columns]
    ev = eigvals(gram, 1e-17)
    rank = sum(t > 1e-12*ev[-1] for t in ev)
    return rank, sqrt(max(0, ev[0])/ev[-1])


def main():
    radial()
    static_source()
    static()
    oblique = cartesian_checks(fixed_tests())
    for degrees, six, eight in [(30, 0.00275, 0.000815), (60, 0.0271, 0.0108),
                                (75, 0.0303, 0.0165), (90, 0, 0)]:
        direct = oblique(degrees)
        for count, target in ((6, six), (8, eight)):
            rank, ratio = crossing(degrees, count == 8, direct)
            print(f"{count} readings at {degrees:2} deg | rank {rank}, singular ratio {ratio:.7g}")
            check(rank == (4 if degrees == 90 else count), "real rank")
            if degrees != 90:
                check(float(f"{ratio:.3g}") == target, "conditioning")
    table()
    print("All checks passed.")


if __name__ == "__main__":
    main()
