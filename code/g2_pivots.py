import sys, random
from g2_derivations import *

def greedy(A, units, free_init=()):
    ncols = len(A[0])
    remaining = set(range(ncols)) - set(free_init)
    pivots = []
    used_rows = set()
    progress = True
    while progress:
        progress = False
        for r, row in enumerate(A):
            if r in used_rows: continue
            nz = [c for c in remaining if row[c] != 0]
            if len(nz) == 1 and row[nz[0]] in units:
                pivots.append((r, nz[0]))
                used_rows.add(r)
                remaining.discard(nz[0])
                progress = True
    return pivots, remaining

if __name__ == "__main__":
    O = tensor_from_mul(lambda x, y: cd_mul_vec(3, x, y), 8)
    Z = tensor_from_mul(zorn_mul, 8)
    for name, T, units in [("oct", O, (1, -1)), ("oct2", O, (1, -1, 2, -2)), ("zorn", Z, (1, -1))]:
        A = derivation_matrix(T, 8)
        # choose free columns: complement of pivot columns of rref of the kernel... try rank pivots of A
        r, piv, M = rank(A)
        free = [c for c in range(64) if c not in piv]
        pv, rem = greedy(A, units, free)
        print(name, "free", free, "pivots found", len(pv), "remaining", sorted(rem))
