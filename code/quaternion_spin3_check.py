"""Checks the identification of the quaternions with the even Clifford algebra of v1^2+v2^2+v3^2:
i -> -e23 (blade 6), j -> e13 (blade 5), k -> -e12 (blade 3), and that q e_i q-bar acts on vectors
by the catalogue's quaternion rotation matrix."""
from fractions import Fraction as Fr
import sympy as sp
from clifford_blade_check import mul, conj, alpha, word_to_blade
eps = [1, 1, 1]
a, b, c, d = sp.symbols('a b c d')
def psi(a, b, c, d):
    x = [0] * 8; x[0] = a; x[6] = -b; x[5] = c; x[3] = -d
    return x
def smul(x, y):
    z = [0] * 8
    for i in range(8):
        for j in range(8):
            if x[i] == 0 or y[j] == 0: continue
            co, k = word_to_blade([s for s in range(3) if (i >> s) & 1] + [s for s in range(3) if (j >> s) & 1], eps)
            z[k] += co * x[i] * y[j]
    return [sp.expand(t) for t in z]
I = psi(0, 1, 0, 0); J = psi(0, 0, 1, 0); K = psi(0, 0, 0, 1); one = psi(1, 0, 0, 0)
neg = lambda x: [-t for t in x]
assert smul(I, I) == neg(one) and smul(J, J) == neg(one) and smul(I, J) == K and smul(J, I) == neg(K)
q = psi(a, b, c, d)
qbar = [sp.expand(t) for t in conj(q)]
assert qbar == psi(a, -b, -c, -d)
R = sp.Matrix([[a**2+b**2-c**2-d**2, 2*(b*c-a*d), 2*(b*d+a*c)],
               [2*(b*c+a*d), a**2-b**2+c**2-d**2, 2*(c*d-a*b)],
               [2*(b*d-a*c), 2*(c*d+a*b), a**2-b**2-c**2+d**2]])
for i in range(3):
    e = [0] * 8; e[1 << i] = 1
    w = smul(smul(q, e), qbar)
    for k in range(8):
        if bin(k).count("1") != 1: assert w[k] == 0
    for j in range(3):
        assert sp.expand(w[1 << j] - R[j, i]) == 0
# vec w = psi(pure w) * e123
e7 = [0] * 8; e7[7] = 1
for i, pure in enumerate([I, J, K]):
    v = smul(pure, e7)
    assert v == [1 if k == (1 << i) else 0 for k in range(8)], (i, v)
print("quaternion identification and rotation matrix verified")
