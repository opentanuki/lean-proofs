"""Independent Clifford algebra computations for the Spin/Pin tests: blades are products of
generators in increasing order; products are computed by sorting generator words with
e_i e_j = -e_j e_i (i != j) and e_i e_i = eps_i, not by the sign formula of the Lean code."""
from fractions import Fraction as Fr
import itertools

def blade_word(a, m):
    return [i for i in range(m) if (a >> i) & 1]

def word_to_blade(word, eps):
    """Reduce a word of generators to (coefficient, blade index) by bubble sort."""
    w = list(word); c = Fr(1)
    changed = True
    while changed:
        changed = False
        k = 0
        while k < len(w) - 1:
            if w[k] > w[k + 1]:
                w[k], w[k + 1] = w[k + 1], w[k]; c = -c; changed = True
            elif w[k] == w[k + 1]:
                c *= eps[w[k]]; del w[k:k + 2]; changed = True; continue
            k += 1
    return c, sum(1 << i for i in w)

def mul(x, y, eps):
    m = len(eps); n = 2 ** m
    z = [Fr(0)] * n
    for a in range(n):
        if x[a] == 0: continue
        for b in range(n):
            if y[b] == 0: continue
            c, k = word_to_blade(blade_word(a, m) + blade_word(b, m), eps)
            z[k] += c * x[a] * y[b]
    return z

def grade(a): return bin(a).count("1")
def alpha(x): return [(-1) ** grade(a) * v for a, v in enumerate(x)]
def rev(x): return [(-1) ** (grade(a) * (grade(a) - 1) // 2) * v for a, v in enumerate(x)]
def conj(x): return alpha(rev(x))

def twisted(x, eps):
    m = len(eps); n = 2 ** m
    M = [[None] * m for _ in range(m)]
    for i in range(m):
        e = [Fr(0)] * n; e[1 << i] = Fr(1)
        w = mul(mul(alpha(x), e, eps), conj(x), eps)
        for a in range(n):
            if grade(a) != 1: assert w[a] == 0, (x, i, a, w)
        for j in range(m):
            M[j][i] = w[1 << j]
    return M

def fmt(M):
    return "!![" + "; ".join(", ".join(str(v) for v in r) for r in M) + "]"

if __name__ == "__main__":
    eps = [Fr(1)] * 3
    x = [Fr(0)] * 8; x[0] = Fr(3, 5); x[3] = Fr(4, 5)
    print("x x̄ =", mul(x, conj(x), eps))
    M = twisted(x, eps)
    print("spin twisted matrix", fmt(M))
    # a second spin element, product of two unit-norm rotors in different planes
    y = [Fr(0)] * 8; y[0] = Fr(5, 13); y[6] = Fr(12, 13)   # 5/13 + 12/13 e2e3
    xy = mul(x, y, eps)
    print("xy =", xy, "twisted", fmt(twisted(xy, eps)))
    epsm = [Fr(-1)] * 3
    v = [Fr(0)] * 8; v[1] = Fr(3, 5); v[2] = Fr(4, 5)
    print("v v̄ =", mul(v, conj(v), epsm))
    print("pin twisted matrix", fmt(twisted(v, epsm)))
    # determinant check
    import sympy
    print("det spin", sympy.Matrix(M).det(), "det pin", sympy.Matrix(twisted(v, epsm)).det())
    # sign convention check against the catalogue: Blade.sign formula
    def sign(a, b, eps):
        m = len(eps)
        sw = sum(1 for s in range(m) for t in range(m) if t < s and (a >> s) & 1 and (b >> t) & 1)
        p = Fr(1)
        for s in range(m):
            if (a >> s) & 1 and (b >> s) & 1: p *= eps[s]
        return (-1) ** sw * p
    for m in range(1, 5):
        for eps2 in itertools.product([Fr(1), Fr(-1), Fr(2)], repeat=m):
            for a in range(2 ** m):
                for b in range(2 ** m):
                    c, k = word_to_blade(blade_word(a, m) + blade_word(b, m), eps2)
                    assert k == a ^ b and c == sign(a, b, eps2)
    print("Blade.sign formula agrees with generator reduction for m <= 4")
