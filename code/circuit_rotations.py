"""Low-dimensional Clifford coordinates and the degree-one Wigner matrix."""

SPIN = {"spinCoveringMap", "pinCoveringMap", "pinGroupInverse", "spinGroupInverse"}


def clifford(inst, ring, indexed, wrap_list):
    name = inst.name
    if name not in SPIN or inst.circuit.values.get("p") != 0 or inst.circuit.values.get("q") != 2:
        return None
    facts = [
        "  have hGrade (i : Fin 4) : Blade.grade 2 i = ![0, 1, 1, 2] i := by",
        "    fin_cases i <;> decide +kernel",
        "  have hCard (i : Fin 4) :",
        "      (Finset.univ.filter fun j : Fin 2 => (i : ℕ).testBit j).card = ![0, 1, 1, 2] i :=",
        "    hGrade i",
    ]
    if name == "spinGroupInverse":
        return facts + [
            "  simp only [spinGroupInverse, cliffordConjugation, CliffordAlgebras.basis,",
            "    structAlg_sum_smul_basis, StructAlg.basis_repr, StructAlg.constr_smul_basis_apply,",
            "    structAlg_equivFun_symm_apply_apply]",
            "  fin_cases k <;> simp +decide [program, hCard] <;> ring",
        ]
    facts += [
        "  have hSwaps (i j : Fin 4) : Blade.swaps 2 i j =",
        "      (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 1; 0, 1, 0, 1] :",
        "        Matrix (Fin 4) (Fin 4) ℕ) i j := by",
        "    fin_cases i <;> fin_cases j <;> decide +kernel",
    ]
    x = inst.circuit.args[0]
    facts += [
        f"  let ε : Fin 2 → MvPolynomial (Fin 4) {ring} :=",
        f"    fun i => C (LieGroups.signature 0 2 {ring} i)",
        f"  let z : StructAlg (MvPolynomial (Fin 4) {ring}) (Blade.tensor ε) := fun i => X i",
        f"  have hS (i j : Fin 4) : Blade.sign ε i j =",
        "      (!![1, 1, 1, 1; 1, -1, 1, -1; 1, -1, -1, 1; 1, 1, -1, -1] :",
        f"        Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) {ring})) i j := by",
        "    simp only [Blade.sign, hSwaps]",
        "    fin_cases i <;> fin_cases j <;>",
        "      simp +decide [Fin.prod_univ_two, ε, LieGroups.signature]",
        f"  have hMul (a b : StructAlg (MvPolynomial (Fin 4) {ring}) (Blade.tensor ε)) (c : Fin 4) :",
        "      (a * b) c = ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,",
        "        a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,",
        "        a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,",
        "        a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0] c := by",
        "    rw [StructAlg.mul_apply]",
        "    simp only [Blade.tensor, hS]",
        "    fin_cases c <;> simp +decide [Fin.sum_univ_succ] <;> ring",
        "  have hc (i : Fin 4) : Clifford.conjugation z i =",
        "      ![X 0, -X 1, -X 2, -X 3] i := by",
        "    rw [Clifford.conjugation_apply, hGrade, hSwaps]",
        "    fin_cases i <;> simp [z]",
        "  have ha (i : Fin 4) : Clifford.gradeInvolution z i =",
        "      ![X 0, -X 1, -X 2, X 3] i := by",
        "    rw [Clifford.gradeInvolution_apply, hGrade]",
        "    fin_cases i <;> simp [z]",
        "  have hz (i : Fin 4) : z i = X i := rfl",
    ]
    norm = "(z * Clifford.conjugation z) 0"
    if name == "pinGroupInverse":
        facts += [
            f"  have hInv (i : Fin 4) : cliffordConjugation 0 2 (MvPolynomial (Fin 4) {ring}) (fun j => X j) i =",
            "      ![X 0, -X 1, -X 2, -X 3] i := by",
            "    refine Eq.trans (cliffordConjugation_apply (p := 0) (q := 2)",
            f"      (R := MvPolynomial (Fin 4) {ring}) (fun j => X j) i) ?_",
            "    fin_cases i <;> simp +decide [hCard]",
            "  rw [pinGroupInverse]",
            f"  change program {ring} {x} k = eval {x} ({norm} *",
            f"    cliffordConjugation 0 2 (MvPolynomial (Fin 4) {ring}) (fun j => X j) k)",
            "  rw [hInv]",
            "  fin_cases k",
        ]
    else:
        facts += [
            f"  let b (j : Fin 4) : StructAlg (MvPolynomial (Fin 4) {ring}) (Blade.tensor ε) :=",
            "    StructAlg.basis j",
            "  fin_cases k",
        ]
        for o in range(4):
            row, col = divmod(o, 2)
            value = f"(Clifford.gradeInvolution z * b {1 << col} * Clifford.conjugation z) {1 << row}"
            if name == "pinCoveringMap":
                value = norm + " * " + value
            facts += [f"  case' «{o}» =>",
                      f"    change program {ring} {x} {o} = eval {x}",
                      f"      ({value})"]
    return facts + [
        ("  all_goals simp only [hMul, hc, hz]" if name == "pinGroupInverse" else
         "  all_goals simp only [hMul, hc, ha, hz, b, StructAlg.basis_apply]"),
        "  all_goals simp +decide [program]",
        "  all_goals ring",
    ]


def wigner(indexed):
    indices, _ = indexed(3, 3)
    return [
        "  let pos : Fin 3 → Fin 3 := ![1, 2, 0]",
        "  have hY (j : Fin 3) : solidHarmonic (K := ℚ) 1 j = X (pos j) := by",
        "    fin_cases j <;> simp [pos, solidHarmonic, sinHarmonic, cosHarmonic,",
        "      sinPoly_succ, cosPoly_succ, sinPoly_zero, cosPoly_zero, zonalPoly_zero, zonalPoly_one]",
        "  let g := genericMatrix ℚ 3",
        "  have hSub (j : Fin 3) :",
        "      linearSubst g (map (algebraMap ℚ _) (solidHarmonic 1 j)) =",
        "        ∑ a : Fin 3, C (g (pos a) (pos j)) * map (algebraMap ℚ _) (solidHarmonic 1 a) := by",
        "    simp only [hY, map_X, linearSubst_X, Fin.sum_univ_three]",
        "    simp [pos, add_comm, add_left_comm, add_assoc]",
        "  have hW (i j : Fin 3) : SO3Rep.wignerSO3 1 i j = g (pos i) (pos j) := by",
        "    rw [SO3Rep.wignerSO3, Matrix.of_apply]",
        "    simp only [← show g = genericMatrix ℚ 3 from rfl, hSub, coeff_sum, coeff_C_mul,",
        "      coeff_map, Finset.mul_sum]",
        "    rw [Finset.sum_comm]",
        "    have hL (a : Fin 3) (s : SO3Rep.LowIndex 1) :",
        "        algebraMap ℚ (MvPolynomial (Fin 3 × Fin 3) ℚ)",
        "            ((solidHarmonic (K := ℚ) 1 a).coeff (SO3Rep.lowExponent 1 s)) =",
        "          C (SO3Rep.lowMatrix 1 s a) := rfl",
        "    simp only [hL]",
        "    calc _ = ∑ a : Fin 3, C ((SO3Rep.lowInverse 1 * SO3Rep.lowMatrix 1) i a) *",
        "              g (pos a) (pos j) := by",
        "          refine Finset.sum_congr rfl fun a _ => ?_",
        "          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]",
        "          refine Finset.sum_congr rfl fun s _ => ?_",
        "          rw [map_mul]; ring",
        "      _ = _ := by simp [SO3Rep.lowInverse_mul, Matrix.one_apply]",
        *indices,
        "  fin_cases k",
        "  all_goals simp [program, so3WignerDMatrix, OpenTanuki.vecOfMatrix, wignerSO3Quat,",
        "    Matrix.map_apply, hW, g, genericMatrix, pos, hParts, hIndex, quaternionRotationMatrix]",
        "  all_goals ring",
    ]
