"""Exact check of a 2-axis, 1-diagonal orbit construction; requires SymPy."""

from sympy import Matrix, Rational as R


# t = 1-z and u = x²+y². The last orbit is diagonal.
a = R(999, 1000)
b = 5 * a / (14 * a - 5)
c = R(7, 8)
heights = [a, b, c]
radial = [R(8, 3 * (k + 5)) for k in range(4)]
p = []
for i, t in enumerate(heights):
    j, k = [v for index, v in enumerate(heights) if index != i]
    p.append((radial[2] - (j + k) * radial[1] + j * k * radial[0])
             / ((t - j) * (t - k)))

# p_i = W_i u_i and fourth_i = W_i u_i², where W_i is total orbit mass.
fourth = [R(32, 315) * (c - b) / (a - b),
          R(32, 315) * (a - c) / (a - b), R(16, 63)]
mass = [v**2 / f for v, f in zip(p, fourth)]
u = [f / v for v, f in zip(p, fourth)]
assert all(0 < t < 1 and w > 0 for t, w in zip(heights, mass))
assert all(0 < r < n * t**2 for r, n, t in zip(u, [1, 1, 2], heights))
for k in range(4):
    assert sum(w*r*t**k for w, r, t in zip(mass, u, heights)) == radial[k]
for k in range(2):
    assert fourth[0]*a**k + fourth[1]*b**k == R(32, 45*(7+k))
    assert fourth[2]*c**k == R(16, 9*(7+k))

h = [R(4, k+3) - sum(w*t**k for w, t in zip(mass, heights)) for k in range(6)]
# Positive localizing matrices give a positive three-node Gaussian rule in (0,1).
for moments in [h[1:], [h[i] - h[i+1] for i in range(5)]]:
    for size in range(1, 4):
        assert Matrix(size, size, lambda i, j: moments[i+j]).det() > 0
print("Verified off-centre moments, strict interiority, and both positive definite matrices.")
