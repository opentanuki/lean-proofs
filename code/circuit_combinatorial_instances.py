"""Small finite bases, permutations, and algebras of matrix units."""


def incidence(n, ring, wrap):
    m = 2 ** n
    pairs = [(i, j) for i in range(m) for j in range(m) if i | j == j]
    d = len(pairs)
    family = "IncidenceAlgebrasPreorders"
    basis = (f"{family}.basis (2 ^ {n}) ({family}.subsetRel {n}) ({family}.subsetRel_refl {n}) "
             f"({family}.subsetRel_trans {n}) {ring}")
    rows, proofs = [], []
    for i, j in pairs:
        entries = []
        for k, l in pairs:
            if j == k:
                entries.append("B " + str(pairs.index((i, l))))
                proofs.append(f"    · exact {family}.basis_mul_basis (by decide) (by decide)")
            else:
                entries.append("0")
                proofs.append(f"    · exact {family}.basis_mul_basis_eq_zero (by decide)")
        rows.append("![" + ", ".join(entries) + "]")
    return [
        wrap(f"  let B : Module.Basis (Fin {d}) {ring} _ := {basis}", 6),
        f"  have he (i j : Fin {d}) : B i * B j =",
        "      ![" + ",\n        ".join(rows) + "] i j := by",
        "    fin_cases i <;> fin_cases j",
        *proofs,
        f"  change program {ring} x y k = B.repr ((∑ i, x i • B i) * (∑ i, y i • B i)) k",
        "  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, he]",
        "  fin_cases k",
        "  all_goals simp +decide [program, Fin.sum_univ_succ, Finsupp.single_apply]",
        "  all_goals ring",
    ]


def singleton_product(ring):
    return [
        "  let t := scalarAndTwoByTwoSizes 0 1",
        "  let : NeZero (t 0) := ⟨by decide⟩",
        f"  let B : Module.Basis (Fin 4) {ring} _ := ProductsOfMatrixAlgebras.basis (0 + 1) t {ring}",
        f"  have he (u : ProductsOfMatrixAlgebras (0 + 1) t {ring}) (o : Fin 4) :",
        "      B.repr u o = ![u 0 0 0, u 0 0 1, u 0 1 0, u 0 1 1] o := by",
        "    fin_cases o",
        *(f"    · exact ProductsOfMatrixAlgebras.basis_repr (0 + 1) t {ring} u 0 {i} {j}"
          for i in range(2) for j in range(2)),
        f"  have hEntries (u : Fin 4 → {ring}) :",
        "      ((Matrix.single 0 0 (u 0) + (Matrix.single 0 1 (u 1) +",
        f"        (Matrix.single 1 0 (u 2) + Matrix.single 1 1 (u 3)))) : Matrix (Fin 2) (Fin 2) {ring}) =",
        "      !![u 0, u 1; u 2, u 3] := by",
        "    ext i j",
        "    fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]",
        f"  have hInput (u : Fin 4 → {ring}) :",
        "      (∑ i, u i • B i) 0 = !![u 0, u 1; u 2, u 3] := by",
        *(f"    have hb{2*i+j} := ProductsOfMatrixAlgebras.basis_apply (0 + 1) t {ring} 0 {i} {j}\n"
          f"    change B {2*i+j} = _ at hb{2*i+j}"
          for i in range(2) for j in range(2)),
        "    ext i j",
        "    change Fin 2 at i j",
        "    fin_cases i <;> fin_cases j",
        "    all_goals simp +decide [Fin.sum_univ_succ, hb0, hb1, hb2, hb3, Matrix.smul_apply,",
        "      smul_eq_mul]",
        *(f"    case «{i}».«{j}» =>\n"
          f"      exact congrArg (fun m : Matrix (Fin 2) (Fin 2) {ring} => m {i} {j}) (hEntries u)"
          for i in range(2) for j in range(2)),
        f"  change program {ring} x y k = B.repr ((∑ i, x i • B i) * (∑ i, y i • B i)) k",
        "  rw [he]",
        "  have hp : ((∑ i, x i • B i) * (∑ i, y i • B i)) 0 =",
        "      !![x 0, x 1; x 2, x 3] * !![y 0, y 1; y 2, y 3] :=",
        "    congrArg₂ (· * ·) (hInput x) (hInput y)",
        "  simp only [hp]",
        "  fin_cases k",
        *(f"  case «{2*i+j}» =>\n"
          f"    change program {ring} x y {2*i+j} =\n"
          f"      ((!![x 0, x 1; x 2, x 3] * !![y 0, y 1; y 2, y 3]) : Matrix (Fin 2) (Fin 2) {ring}) {i} {j}\n"
          "    simp [program, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring"
          for i in range(2) for j in range(2)),
    ]


def proof(inst, ring, wrap, input_append_fact):
    name = inst.name
    values = inst.circuit.values
    if name == "booleanLatticeIncidenceMultiplication" and values["n"] in (1, 2):
        return incidence(values["n"], ring, wrap)
    if name == "multiplicationInProductsOfScalarAnd2x2MatrixAlgebras" and values == {"a": 0, "b": 1}:
        return singleton_product(ring)
    if name == "bivariateTruncatedPolynomialMultiplication" and values["a"] * values["b"] == 2:
        family = "MultivariateTruncatedPolynomialAlgebras"
        sizes = f"![{values['a']}, {values['b']}]"
        return [
            f"  have ht (i j o : Fin 2) : {family}.tensor 2 {sizes} {ring} i j o =",
            "      if i.val + j.val = o.val then 1 else 0 := by",
            "    fin_cases i <;> fin_cases j <;> fin_cases o",
            f"    all_goals simp +decide [{family}.tensor]",
            f"  have h (T : OpenTanuki.Tensor 2 2 2 {ring}) :",
            f"      let B : Module.Basis (Fin 2) {ring} (StructAlg {ring} T) := StructAlg.basis",
            "      B.repr ((∑ i, u i • B i) * (∑ i, v i • B i)) k =",
            "        ∑ i, ∑ j, T i j k * u i * v j := by",
            "    simp only [structAlg_sum_smul_basis, StructAlg.basis_repr, StructAlg.mul_apply,",
            "      structAlg_equivFun_symm_apply_apply]",
            f"  refine Eq.trans ?_ (h ({family}.tensor 2 {sizes} {ring})).symm",
            "  simp only [ht]",
            "  fin_cases k",
            "  all_goals simp +decide [program, Fin.sum_univ_succ]",
            "  all_goals ring",
        ]
    if name == "partialRotationMonoidAddition" and values["n"] == 2:
        return [
            *input_append_fact(inst.circuit),
            "  rw [← hPoint]",
            f"  have h : program {ring} x y k = eval (Fin.append x y)",
            "      (X (Fin.castAdd 7 k) + X (Fin.natAdd 7 k)) := by",
            "    simp only [map_add, eval_X, Fin.append_left, Fin.append_right]",
            "    fin_cases k <;> rfl",
            "  exact h",
        ]
    if name == "partialRotationMonoidAntiInvolution" and values["n"] == 2:
        return [
            f"  let B : Module.Basis (Fin 7) {ring} _ := PartialRotationMonoidAlgebras.basis 2 {ring}",
            "  let p : Fin 7 → Fin 7 := ![0, 5, 2, 3, 4, 1, 6]",
            f"  have he (i : Fin 7) : partialRotationMonoidAntiInvolution 2 {ring} (B i) = B (p i) := by",
            "    unfold partialRotationMonoidAntiInvolution",
            "    apply basisRelabel_basis",
            "    · fin_cases i <;> decide +kernel",
            "    · intro j",
            "      change Fin 7 at j",
            "      fin_cases i <;> fin_cases j <;> intro hij",
            "      all_goals first | rfl | exact absurd hij (by decide +kernel)",
            f"  change program {ring} x k = B.repr (partialRotationMonoidAntiInvolution 2 {ring}",
            "    (∑ i, x i • B i)) k",
            "  simp only [map_sum, map_smul, he]",
            "  fin_cases k <;> simp +decide [program, p, Fin.sum_univ_succ, Finsupp.single_apply]",
        ]
    return None
