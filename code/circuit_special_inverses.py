"""Finite recurrence and quotient-matrix identities for rational maps."""


def quotient_matrix(name, ring):
    ty = f"RatFun 4 {ring}"
    return [
        f"  let v := vars 4 {ring}",
        f"  let w : Fin 4 → {ty} := ![v 3, -v 1, -v 2, v 0]",
        "  let d := v 0 * v 3 - v 1 * v 2",
        f"  have hd : d ≠ 0 := nonvanishing {ring}",
        "  have hIndex (i j : Fin 2) : finProdFinEquiv ((0 : Fin 1), finProdFinEquiv (i, j)) =",
        "      (!![0, 1; 2, 3] : Matrix (Fin 2) (Fin 2) (Fin 4)) i j := by",
        "    fin_cases i <;> fin_cases j <;> decide",
        f"  have h (g : Polynomial ({ty})) (ha : g.degree ≤ 1) (hb : g.coeff 1 = 1) :",
        "      quotientInverseAt g 1 2 ha hb v = d⁻¹ • w := by",
        "    apply quotientInverseAt_eq g 1 2 ha hb v w d hd",
        "    apply Matrix.ext",
        "    intro i j",
        "    fin_cases i <;> fin_cases j",
        "    all_goals simp [quotientMatrixOfCoords, Matrix.mul_apply, Matrix.smul_apply,",
        "      Fin.sum_univ_succ, hIndex, Algebra.smul_def, Matrix.one_apply, d, w]",
        "    all_goals ring",
        f"  rw [{name}, quotientInverse]",
        "  erw [h]",
        "  fin_cases k",
        "  all_goals simp [program, Pi.smul_apply, smul_eq_mul, w, d, v, div_eq_mul_inv]",
        "  all_goals ring",
    ]


def dirichlet(ring):
    term = "TruncatedDirichletConvolutionAlgebras.inverseCoeff"
    out = [
        f"  have hBase (x : ℕ → RatFun 4 {ring}) : {term} x 1 = (x 1)⁻¹ := by",
        f"    rw [{term}, ite_eq_left (by decide)]",
    ]
    for m, divisors in [(2, [2]), (3, [3]), (4, [2, 4])]:
        out += [
            f"  have hStep{m} (x : ℕ → RatFun 4 {ring}) :",
            f"      {term} x {m} = -(x 1)⁻¹ *",
            "        (" + " + ".join(f"x {a} * {term} x {m // a}" for a in divisors) + ") := by",
            f"    have hd : ((Nat.divisors {m}).filter (1 < ·)) = {{{', '.join(map(str, divisors))}}} := by decide",
            f"    rw [{term}, ite_eq_right (by decide),",
            f"      Finset.sum_attach _ (fun a => x a * {term} x ({m} / a)), hd]",
            "    simp",
        ]
    return [
        *out,
        "  fin_cases k",
        "  all_goals simp +decide [program, truncatedDirichletConvolutionInverse, hStep4, hStep3,",
        "    hStep2, hBase, div_eq_mul_inv]",
        "  all_goals field_simp [hn1]",
        "  all_goals ring",
        "  all_goals simp",
    ]


def rank_three_inverse(ring):
    family = "HermitianJordanAlgebrasRankThree"
    ty = f"RatFun 6 {ring}"
    return [
        f"  have htwo : (2 : {ty}) ≠ 0 := by",
        f"    simpa only [map_ofNat] using (map_ne_zero (algebraMap {ring} ({ty}))).mpr (Invertible.ne_zero (2 : {ring}))",
        f"  have hSquare (x : Fin 6 → {ty}) (q : Fin 6) :",
        f"      {family}.jordanCoords 1 _ x x q =",
        "      ![x 0 ^ 2 + x 3 ^ 2 + x 4 ^ 2, x 1 ^ 2 + x 3 ^ 2 + x 5 ^ 2,",
        "        x 2 ^ 2 + x 4 ^ 2 + x 5 ^ 2, (x 0 + x 1) * x 3 + x 4 * x 5,",
        "        (x 0 + x 2) * x 4 + x 3 * x 5, (x 1 + x 2) * x 5 + x 3 * x 4] q := by",
        "    fin_cases q",
        f"    all_goals simp +decide [{family}.jordanCoords,",
        f"      {family}.coord, {family}.matMul,",
        f"      {family}.entry, {family}.cdMul,",
        f"      {family}.cdConj, {family}.coordAt,",
        "      Fin.sum_univ_succ, OpenTanuki.cdSign, Finset.sum_apply]",
        "    all_goals field_simp",
        "    all_goals ring",
        "    all_goals exact Or.inl trivial",
        "  fin_cases k",
        f"  all_goals simp +decide [program, hermitianRankThreeJordanInverse, {family}.inverse,",
        f"    {family}.sharp, hSquare, {family}.det,",
        f"    {family}.norm, {family}.entry,",
        f"    {family}.cdMul, {family}.cdConj,",
        f"    {family}.coordAt, Fin.sum_univ_succ, OpenTanuki.cdSign]",
        "  all_goals ring",
    ]


def interpolation(ring):
    lines = []
    for i in range(4):
        a, b, c = (j for j in range(4) if j != i)
        lines += [
            f"  have hTerm{i} (f : Fin 4 → Polynomial (RatFun 8 {ring})) :",
            f"      (∏ j ∈ Finset.univ.erase {i}, f j) = f {a} * (f {b} * f {c}) := by",
            f"    rw [show (Finset.univ : Finset (Fin 4)).erase {i} = {{{a}, {b}, {c}}} by decide +kernel]",
            "    simp +decide",
        ]
    for i in range(4):
        for j in range(i):
            lines += [
                f"  have hNeg{i}{j} : vars 8 {ring} {i} - vars 8 {ring} {j} =",
                f"      -(vars 8 {ring} {j} - vars 8 {ring} {i}) := by rw [neg_sub]",
            ]
    return lines + [
        "  simp only [polynomialInterpolation, Fin.sum_univ_four, hTerm0, hTerm1, hTerm2, hTerm3]",
        "  fin_cases k",
        "  all_goals conv_rhs => simp only [mul_sub, sub_mul, mul_assoc, Polynomial.coeff_sub,",
        "    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,",
        "    Polynomial.coeff_X_mul_zero, Polynomial.coeff_X, Polynomial.coeff_C]",
        "  all_goals simp +decide [program, Fin.castAdd, Fin.natAdd, Fin.castLE,",
        "    Polynomial.coeff_X_mul, div_eq_mul_inv, mul_inv]",
        "  all_goals simp only [hNeg10, hNeg20, hNeg21, hNeg30, hNeg31, hNeg32, inv_neg]",
        "  all_goals ring",
    ]


def proof(circuit, name, ring):
    if name == "polynomialInterpolation" and circuit.values.get("n") == 4:
        return interpolation(ring)
    if name == "quaternionMatrixInverse" and circuit.values.get("n") == 1:
        return [
            f"  let x := vars 4 {ring}",
            f"  let y : Fin 4 → RatFun 4 {ring} := ![x 0, -x 1, -x 2, -x 3]",
            "  let c := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2",
            f"  have hc : c ≠ 0 := nonvanishing {ring}",
            "  have hIndex (i : Fin 4) (j : Fin 1) : finProdFinEquiv (i, j) = i := by",
            "    fin_cases i <;> fin_cases j <;> decide",
            "  have hParts (i : Fin 4) : (@finProdFinEquiv 4 1).symm i = (i, 0) := by",
            "    fin_cases i <;> decide",
            "  have he : quaternionMatrixInverseAt 1 x = c⁻¹ • y := by",
            "    apply quaternionMatrixInverseAt_eq 1 x y c hc",
            "    apply Matrix.ext",
            "    intro i j",
            "    fin_cases i <;> fin_cases j",
            "    all_goals simp [quaternionLeftMultiplicationMatrix, Matrix.mul_apply, Matrix.smul_apply,",
            "      Matrix.one_apply, Fin.sum_univ_succ, hIndex, hParts, c, y]",
            "    all_goals ring",
            "  rw [quaternionMatrixInverse, he]",
            "  fin_cases k <;> simp [program, x, c, y, div_eq_mul_inv] <;> ring",
        ]
    if name == "hermitianRankThreeJordanInverse" and circuit.values.get("m") == 1:
        return rank_three_inverse(ring)
    if name in ("matrixInverseOverTruncatedPolynomials", "matrixInverseOverFieldExtensions") and \
            circuit.values.get("n") == 2 and circuit.values.get("d") == 1:
        return quotient_matrix(name, ring)
    if name == "truncatedDirichletConvolutionInverse" and circuit.values.get("n") == 4:
        return dirichlet(ring)
    return None
