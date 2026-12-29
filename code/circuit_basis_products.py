"""Structure constants computed in an explicitly identified basis."""

def green_table():
    basis = [[1], [0, 1], [-1, 0, 1], [0, -2, 0, 1], [1, 0, -3, 0, 1]]
    modulus = [-2, 1, 6, -3, -2, 1]

    def product(x, y):
        poly = [0] * 9
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                poly[i + j] += a * b
        quotient = [0] * 4
        coordinates = [0] * 5
        for m in reversed(range(4)):
            quotient[m] = poly[m + 5]
            for i, a in enumerate(modulus):
                poly[m + i] -= quotient[m] * a
        for k in reversed(range(5)):
            coordinates[k] = poly[k]
            for i, a in enumerate(basis[k]):
                poly[i] -= coordinates[k] * a
        assert not any(poly)
        return coordinates, tuple(quotient)

    entries = [[product(x, y) for y in basis] for x in basis]
    return [[c for c, _ in row] for row in entries], sorted({q for row in entries for _, q in row if any(q)})


def green(g, ring):
    tensor, quotients = green_table()
    basis = f"GreenAlgebrasCyclicPrimeOrder.basis 5 {ring}"
    mod = f"GreenAlgebrasCyclicPrimeOrder.modulus 5 {ring}"
    cheb = "Polynomial.Chebyshev.S"
    choices = []
    for quotient in quotients:
        term = g.polynomial_text(quotient).replace("Polynomial.X", "t").replace("Polynomial.C ", "")
        choices.append(f"      | linear_combination (norm := ring1) ({term}) * hMod")
    facts = [
        f"  let t := AdjoinRoot.mk ({mod}) Polynomial.X",
        f"  have hs2 : {cheb} {ring} 2 = Polynomial.X ^ 2 - 1 := by",
        f"    have h := {cheb}_add_two {ring} 0",
        f"    norm_num [{cheb}_one, {cheb}_zero] at h",
        "    rw [h]; ring",
        f"  have hs3 : {cheb} {ring} 3 = Polynomial.X ^ 3 - 2 * Polynomial.X := by",
        f"    have h := {cheb}_add_two {ring} 1",
        f"    norm_num [hs2, {cheb}_one] at h",
        "    rw [h]; ring",
        f"  have hs4 : {cheb} {ring} 4 = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by",
        f"    have h := {cheb}_add_two {ring} 2",
        "    norm_num [hs2, hs3] at h",
        "    rw [h]; ring",
        "  have hMod : (t - 2) * (t ^ 4 - 3 * t ^ 2 + 1) = 0 := by",
        f"    have h := AdjoinRoot.mk_self (f := {mod})",
        f"    change AdjoinRoot.mk ({mod})",
        f"      ((Polynomial.X - Polynomial.C 2) * {cheb} {ring} 4) = 0 at h",
        "    simpa [hs4, t, map_ofNat] using h",
        f"  have hb (i : Fin 5) : {basis} i =",
        "      ![1, t, t ^ 2 - 1, t ^ 3 - 2 * t, t ^ 4 - 3 * t ^ 2 + 1] i := by",
        "    rw [GreenAlgebrasCyclicPrimeOrder.basis_apply]",
        f"    fin_cases i <;> norm_num [t, {cheb}_zero, {cheb}_one, hs2, hs3, hs4, map_ofNat]",
        *g.load_rule("circuit_algebra_tables").table(tensor, ring),
        f"  have hMul (i j : Fin 5) : {basis} i * {basis} j =",
        f"      ∑ k, values i j k • {basis} k := by",
        "    fin_cases i <;> fin_cases j",
        "    all_goals simp [hb, values, Fin.sum_univ_succ, Algebra.smul_def, map_ofNat]",
        "    all_goals first",
        "      | ring1",
        *choices,
        f"  have hTable (i j o : Fin 5) : OpenTanuki.structureTensor ({basis}) i j o = values i j o := by",
        "    rw [OpenTanuki.structureTensor_apply, hMul, Module.Basis.repr_sum_self]",
    ]
    return tensor, [1, 0, 0, 0, 0], facts


def green_proof(g, inst, ring, closings):
    _, _, facts = green(g, ring)
    if inst.name.endswith("Squaring"):
        facts.extend([f"  rw [{inst.name}]", "  erw [eval_diagonalPolynomial_sum]"])
    else:
        facts.append(f"  rw [{inst.name}]")
    return facts + [
        "  simp only [LinearMap.mul_apply', repr_mul_eq_structureTensor, Module.Basis.repr_sum_self,",
        "    hTable]",
        "  fin_cases k",
        "  all_goals simp [program, values, Fin.sum_univ_succ]",
        *closings,
    ]


def two_block(g, ring):
    positions = [(i, j) for i in range(3) for j in range(3) if i == 0 or j >= 1]
    tensor = [[[int(b == c and (a, e) == ij) for ij in positions]
               for c, e in positions] for a, b in positions]
    unit = [int(a == b) for a, b in positions]
    basis = f"TwoBlockUpperTriangularMatrixAlgebras.basis 1 2 {ring}"
    facts = [
        "  let pos : Fin 7 → Fin 3 × Fin 3 :=",
        "    ![" + ", ".join(f"({i}, {j})" for i, j in positions) + "]",
        f"  have hB (i : Fin 7) : (({basis} i).1) =",
        "      Matrix.single (pos i).1 (pos i).2 1 := by",
        "    fin_cases i",
    ]
    facts.extend(f"    · exact TwoBlockUpperTriangularMatrixAlgebras.basis_apply 1 2 {ring} {i} {j} (by decide)"
                 for i, j in positions)
    facts += [
        f"  have hOut (u : TwoBlockUpperTriangularMatrixAlgebras 1 2 {ring}) (i : Fin 7) :",
        f"      ({basis}).repr u i = u.1 (pos i).1 (pos i).2 := by",
        "    fin_cases i",
    ]
    facts.extend(f"    · exact TwoBlockUpperTriangularMatrixAlgebras.basis_repr 1 2 {ring} u {i} {j} (by decide)"
                 for i, j in positions)
    facts += [
        *g.load_rule("circuit_algebra_tables").table(tensor, ring),
        f"  have hTable (i j o : Fin 7) : structureTensor ({basis}) i j o = values i j o := by",
        "    rw [structureTensor_apply, hOut, Subalgebra.coe_mul, hB, hB, Matrix.mul_apply]",
        "    simp only [Matrix.single_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]",
        "    fin_cases i <;> fin_cases j <;> fin_cases o <;> simp +decide [pos, values]",
    ]
    return tensor, unit, facts
