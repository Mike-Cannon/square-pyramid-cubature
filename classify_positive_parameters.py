"""Isolate the admissible shifted heights for each optimal positive interior pattern."""
import sympy as sp

p = sp.symbols("p")
q = (29*p - 63)/(7*p - 29)
heights = [(1 + t)/8 for t in (p, q, sp.Integer(0))]
factor = sp.factor
a = factor((116 - 28*q)/(p*(p - q)))
b = factor((116 - 28*p)/(q*(q - p)))
radial = [a, b, factor(84 - a - b)]


def inequalities(repeated_axes):
    B, L = (8, 20) if repeated_axes else (20, 8)
    quartic = [factor(B*q/(q - p)), factor(B*p/(p - q)), L]
    masses = [factor(u**2/(315*f)) for u, f in zip(radial, quartic)]
    # Check all horizontal moments symbolically before isolating any roots.
    shifted = [p, q, sp.Integer(0)]
    for k, target in enumerate([84, 28, 116, 252]):
        assert factor(sum(u*t**k for u, t in zip(radial, shifted)) - target) == 0
    assert factor(sum(quartic[:2]) - B) == 0
    assert factor(quartic[0]*p + quartic[1]*q) == 0
    conditions = list(radial)
    for i, z in enumerate(heights):
        is_axis = repeated_axes == (i < 2)
        x_squared = (2 if is_axis else 1)*quartic[i]/radial[i]
        conditions.append(factor((1-z)**2 - x_squared))
    residual = [factor(sp.Rational(8, (k+1)*(k+2)*(k+3))
                       - sum(m*z**k for m, z in zip(masses, heights))) for k in range(6)]
    for sequence in (residual[1:], [factor(residual[k] - residual[k+1]) for k in range(5)]):
        for size in range(1, 4):
            matrix = sp.Matrix(size, size, lambda i, j: sequence[i+j])
            conditions.append(factor(matrix.det(method="domain-ge")))
    return conditions


def admissible_cells(conditions):
    # Strict inequalities exclude every zero or pole of a reduced condition.
    factors = {poly for expr in conditions for part in sp.fraction(expr)
               for poly, _ in sp.factor_list(part)[1]}
    ends = [(sp.Integer(-1), sp.Integer(-1), p+1), (sp.Integer(0), sp.Integer(0), p)]
    for poly in factors:
        for (lo, hi), _ in sp.polys.polytools.intervals(
                poly, eps=sp.Rational(1, 10**23), inf=-1, sup=0):
            if lo == hi and lo in (-1, 0):
                continue
            ends.append((lo, hi, poly))
    ends.sort(key=lambda endpoint: endpoint[0])
    for left, right in zip(ends, ends[1:]):
        assert left[1] < right[0], "refine overlapping isolating intervals"
        sample = (left[1] + right[0])/2
        if all(expr.subs(p, sample) > 0 for expr in conditions):
            yield left, right


# Coefficients in descending powers of the shifted lower height.
AXIS = sp.Poly.from_list([
    267488067, -1187680522, -607008591, 6569155684, -204224075, -9294382650,
    -3726399625], p).as_expr()
DIAGONAL = sp.Poly.from_list([
    116258919, -441394058, 154876904, 501620042, 149055985], p).as_expr()


def variations(chain, t):
    signs = [sp.sign(f.subs(p, t)) for f in chain]
    nonzero = [v for v in signs if v]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


def root_count(f, left, right):
    # Only called on polynomials nonzero at both rational endpoints.
    assert f.subs(p, left) != 0 and f.subs(p, right) != 0
    chain = sp.sturm(f, p)
    return variations(chain, left) - variations(chain, right)


def verify_short_certificate(axes):
    """Independent Sturm calculation for the compact sign proof in the paper."""
    R = sp.Rational
    tests = inequalities(axes)
    polynomial = AXIS if axes else DIAGONAL
    if axes:
        assert factor(tests[8] * 8001504000*p**3*(29*p-63)**3 + AXIS) == 0
        left, right, sample = -1, R(-930, 1000), R(-124, 125)
        main = [-1, R(-931,1000), right, R(-55,100)]
        assert [root_count(polynomial,a,b) for a,b in zip(main, main[1:])] == [0,1,0]
        n = sp.fraction(tests[6])[0]
        assert root_count(n,main[-1],0) == 0 and n.subs(p,0) < 0
    else:
        assert factor(tests[8]*4000752000*p**3*(29*p-63)**3
                      + (7*p**2-14*p-5)*DIAGONAL) == 0
        assert factor(tests[2]*p*(29*p-63)-320*(7*p**2-14*p-5)) == 0
        left, right, sample = R(-512,1000), R(-444,1000), R(-1,2)
        main = [-1, left, R(-511,1000), R(-445,1000), right, 0]
        assert [root_count(polynomial,a,b) for a,b in zip(main, main[1:])] == [0,1,0,1,0]
    assert polynomial.subs(p, -1) * polynomial.subs(p,sample) != 0
    assert polynomial.subs(p,sample) < 0
    assert polynomial.subs(p,main[-1]) > 0
    assert sp.gcd(polynomial,sp.diff(polynomial,p)) == 1
    for index, condition in enumerate(tests):
        if index == 8:
            continue
        assert condition.subs(p,sample) > 0
        for term in sp.fraction(condition):
            assert root_count(term,left,right) == 0
    return main, [variations(sp.sturm(polynomial,p), t) for t in main]


if __name__ == "__main__":
    for axes in (True, False):
        print("Two axis orbits" if axes else "Two diagonal orbits")
        print("Sturm endpoints and variations:", verify_short_certificate(axes))
        cells = list(admissible_cells(inequalities(axes)))
        assert len(cells) == 1
        expected = [p+1, AXIS] if axes else [DIAGONAL, DIAGONAL]
        assert [endpoint[2] for endpoint in cells[0]] == expected
        for cell in cells:
            for lo, hi, poly in cell:
                print(float((lo+hi)/2), poly, "isolated in", (lo, hi))
