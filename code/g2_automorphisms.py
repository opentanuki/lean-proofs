"""Finds signed permutation matrices that are automorphisms of the octonions (Cayley-Dickson A_3),
by brute force over the product computed with the doubling formula."""
import itertools
from g2_derivations import cd_mul_vec, tensor_from_mul, zorn_mul
O = tensor_from_mul(lambda x, y: cd_mul_vec(3, x, y), 8)
def is_aut(perm, signs, T):
    # g e_i = signs[i] e_{perm[i]}
    for i in range(8):
        for j in range(8):
            for k in range(8):
                lhs = sum(T.get((i, j, l), 0) * (signs[l] if perm[l] == k else 0) for l in range(8))
                rhs = sum(T.get((a, b, k), 0) * (signs[i] if perm[i] == a else 0) * (signs[j] if perm[j] == b else 0)
                          for a in range(8) for b in range(8))
                if lhs != rhs: return False
    return True
found = []
for p in itertools.permutations(range(1, 8)):
    perm = (0,) + p
    for sg in itertools.product([1, -1], repeat=7):
        signs = (1,) + sg
        if is_aut(perm, signs, O):
            found.append((perm, signs))
    if len(found) > 40: break
print(len(found))
# choose one of order 3 that is not diagonal
def order(perm):
    p = list(range(8)); n = 0
    while True:
        p = [perm[x] for x in p]; n += 1
        if p == list(range(8)): return n
for perm, signs in found:
    if order(perm) == 3:
        M = [[0] * 8 for _ in range(8)]
        for i in range(8): M[perm[i]][i] = signs[i]
        print(perm, signs)
        print("!![" + "; ".join(", ".join(str(v) for v in r) for r in M) + "]")
        break
for perm, signs in found:
    if perm != tuple(range(8)):
        M = [[0] * 8 for _ in range(8)]
        for i in range(8): M[perm[i]][i] = signs[i]
        print("nontrivial", perm, signs, "order", order(perm))
        print("!![" + "; ".join(", ".join(str(v) for v in r) for r in M) + "]")
        break
