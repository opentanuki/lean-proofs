"""Checks the real 4x4 form of SU(2) used for SU(2) = Sp(1): for q = a + bi + cj + dk the complex
matrix [[a + bi, -(c + di)], [c - di, a - bi]] has the real form [[A, -B], [B, A]] below; the map
is multiplicative, sends conjugation to transposition, commutes with the complex structure, has
complex determinant a^2 + b^2 + c^2 + d^2, and q is read back as (g00, g20, -g01, -g21)."""
import sympy as sp
a, b, c, d, e, f, g, h = sp.symbols('a b c d e f g h')
def su(a, b, c, d):
    return sp.Matrix([[a, -c, -b, d], [c, a, d, b], [b, -d, a, -c], [-d, -b, c, a]])
def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2)
p, q = (a, b, c, d), (e, f, g, h)
assert sp.expand(su(*qmul(p, q)) - su(*p) * su(*q)) == sp.zeros(4)
assert su(a, -b, -c, -d) == su(a, b, c, d).T
J = sp.Matrix([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]])
assert su(a, b, c, d) * J == J * su(a, b, c, d)
M = su(a, b, c, d)
Z = sp.Matrix([[M[0, 0] + sp.I * M[2, 0], M[0, 1] + sp.I * M[2, 1]],
               [M[1, 0] + sp.I * M[3, 0], M[1, 1] + sp.I * M[3, 1]]])
assert sp.expand(Z.det() - (a**2 + b**2 + c**2 + d**2)) == 0
assert (M[0, 0], M[2, 0], -M[0, 1], -M[2, 1]) == (a, b, c, d)
print("SU(2) real form of quaternions verified")
