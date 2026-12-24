"""Independent computation of the derivation algebras of the octonions (Cayley-Dickson A_3 with
the doubling (a,b)(c,d) = (ac - d^* b, da + b c^*)) and of the split octonions (Zorn's product),
over Q and over small prime fields."""
from fractions import Fraction
import itertools, sys

def cd_mul_vec(n, x, y):
    """Product by the doubling formula, recursively, on coordinate lists of length 2^n."""
    if n == 0:
        return [x[0] * y[0]]
    h = 2 ** (n - 1)
    a, b = x[:h], x[h:]
    c, d = y[:h], y[h:]
    conj = lambda v: [v[0]] + [-t for t in v[1:]]
    ac = cd_mul_vec(n - 1, a, c)
    db = cd_mul_vec(n - 1, conj(d), b)
    da = cd_mul_vec(n - 1, d, a)
    bc = cd_mul_vec(n - 1, b, conj(c))
    return [p - q for p, q in zip(ac, db)] + [p + q for p, q in zip(da, bc)]

def tensor_from_mul(mul, dim):
    T = {}
    for i in range(dim):
        for j in range(dim):
            ei = [0] * dim; ei[i] = 1
            ej = [0] * dim; ej[j] = 1
            p = mul(ei, ej)
            for k in range(dim):
                if p[k] != 0:
                    T[(i, j, k)] = p[k]
    return T

def zorn_mul(p, q):
    a, u, v, b = p[0], p[1:4], p[4:7], p[7]
    c, x, y, d = q[0], q[1:4], q[4:7], q[7]
    dot = lambda s, t: sum(si * ti for si, ti in zip(s, t))
    cross = lambda s, t: [s[1] * t[2] - s[2] * t[1], s[2] * t[0] - s[0] * t[2], s[0] * t[1] - s[1] * t[0]]
    vy = cross(v, y); ux = cross(u, x)
    s = [a * x[k] + d * u[k] - vy[k] for k in range(3)]
    t = [c * v[k] + b * y[k] + ux[k] for k in range(3)]
    return [a * c + dot(u, y)] + s + t + [dot(v, x) + b * d]

def derivation_matrix(T, dim):
    """Rows indexed by (i,j,k): coefficient of D[r][c] (variable index r*dim+c) in
    (D(e_i e_j) - D(e_i) e_j - e_i D(e_j))_k."""
    rows = []
    for i in range(dim):
        for j in range(dim):
            for k in range(dim):
                row = [0] * (dim * dim)
                for l in range(dim):
                    t = T.get((i, j, l), 0)
                    if t: row[k * dim + l] += t
                for a in range(dim):
                    t = T.get((a, j, k), 0)
                    if t: row[a * dim + i] -= t
                for b in range(dim):
                    t = T.get((i, b, k), 0)
                    if t: row[b * dim + j] -= t
                rows.append(row)
    return rows

def rank(rows, p=None):
    M = [[Fraction(x) if p is None else x % p for x in r] for r in rows]
    nrows, ncols = len(M), len(M[0])
    r = 0
    pivots = []
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = (1 / M[r][c]) if p is None else pow(M[r][c], p - 2, p)
        M[r] = [x * inv if p is None else (x * inv) % p for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y if p is None else (x - f * y) % p for x, y in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    return r, pivots, M

if __name__ == "__main__":
    O = tensor_from_mul(lambda x, y: cd_mul_vec(3, x, y), 8)
    Z = tensor_from_mul(zorn_mul, 8)
    for name, T in [("octonions", O), ("split octonions", Z)]:
        A = derivation_matrix(T, 8)
        for p in [None, 2, 3, 5, 7]:
            r, _, _ = rank(A, p)
            print(name, "p =", p, "rank", r, "derivation dimension", 64 - r)
