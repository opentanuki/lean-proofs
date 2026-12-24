from g2_derivations import cd_mul_vec, tensor_from_mul
def cds(n, i, j):
    if n == 0: return 1
    h = 2 ** (n - 1)
    if i < h:
        return cds(n - 1, i, j) if j < h else cds(n - 1, j - h, i)
    if j < h:
        return (1 if j == 0 else -1) * cds(n - 1, i - h, j)
    return -((1 if j - h == 0 else -1) * cds(n - 1, j - h, i - h))
for n in range(1, 5):
    d = 2 ** n
    T = tensor_from_mul(lambda x, y: cd_mul_vec(n, x, y), d)
    T2 = {(i, j, i ^ j): cds(n, i, j) for i in range(d) for j in range(d)}
    assert T == T2, n
print("cdSign agrees with the doubling formula for n = 1..4")
