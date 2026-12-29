"""Small unit tensors and the two-step multicomplex norm."""

def product_coefficients(inst, d, ring):
    if d != 4:
        return None
    if inst.name == "preprojectiveTypeAInverse" and inst.values.get("n") == "2":
        def coefficient(i, j, k):
            a, b = divmod(i, 2)
            c, e = divmod(j, 2)
            return int(b == c and k == 2 * a + e and abs(a - b) + abs(c - e) == abs(a - e))

        unit = [1, 0, 0, 1]
        expr = f"PreprojectiveAlgebrasTypeA.tensor 2 {ring}"
        test = ("PreprojectiveAlgebrasTypeA.IsProduct (PreprojectiveAlgebrasTypeA.indexEquiv 2 i) "
                "(PreprojectiveAlgebrasTypeA.indexEquiv 2 j) (PreprojectiveAlgebrasTypeA.indexEquiv 2 o)")
    elif inst.name == "verlindeA1FusionInverse" and inst.values.get("k") == "3":
        def coefficient(i, j, k):
            return int(abs(i - j) <= k <= min(i + j, 6 - i - j) and (i + j + k) % 2 == 0)

        unit = [1, 0, 0, 0]
        expr = f"VerlindeFusionAlgebrasA1.tensor 3 {ring}"
        test = ("((i : ℤ) - j).natAbs ≤ (o : ℕ) ∧ (o : ℕ) ≤ min ((i : ℕ) + j) (2 * 3 - i - j) ∧ "
                "Even ((i : ℕ) + j + o)")
    else:
        return None
    tensor = [[[coefficient(i, j, k) for k in range(d)] for j in range(d)] for i in range(d)]
    def literal(x):
        return "![" + ", ".join(map(literal, x)) + "]" if isinstance(x, list) else str(x)
    facts = [
        "  let values : Fin 4 → Fin 4 → Fin 4 → ℤ :=",
        "    ![" + ",\n      ".join(literal(row) for row in tensor) + "]",
        "  have hTest : ∀ i j o : Fin 4,",
        f"      (if {test} then (1 : ℤ) else 0) = values i j o := by",
        "    unfold values",
        "    decide +kernel",
        f"  have hTable (i j o : Fin 4) : {expr} i j o = (values i j o : {ring}) := by",
        "    rw [← hTest]",
        "    simp only [apply_ite (Int.cast : ℤ → " + ring + "), Int.cast_one, Int.cast_zero]",
        "    rfl",
    ]
    return {"tensor": tensor, "identity": unit, "unit_tensor": expr, "tensor_facts": facts,
            "tensor_theorem": "hTable"}


def multicomplex(ring):
    ty = f"RatFun 4 {ring}"
    return [
        f"  have hZero (x y : Fin 1 → {ty}) (q : Fin 1) :",
        f"      (MulticomplexNumbers.tensor 0 ({ty})).eval x y q = x 0 * y 0 := by",
        "    fin_cases q",
        "    simp [Tensor.eval, MulticomplexNumbers.tensor, MulticomplexNumbers.sign]",
        f"  have hOne (x y : Fin 2 → {ty}) (q : Fin 2) :",
        f"      (MulticomplexNumbers.tensor 1 ({ty})).eval x y q =",
        "      ![x 0 * y 0 - x 1 * y 1, x 0 * y 1 + x 1 * y 0] q := by",
        "    fin_cases q",
        "    all_goals simp +decide [Tensor.eval, MulticomplexNumbers.tensor, MulticomplexNumbers.sign,",
        "      Fin.sum_univ_succ, Finset.univ_unique, Nat.testBit]",
        "    all_goals ring",
        "  fin_cases k",
        "  all_goals simp +decide [program, multicomplexInverse, MulticomplexNumbers.inv,",
        "    hZero, hOne, div_eq_mul_inv]",
        "  all_goals ring",
    ]
