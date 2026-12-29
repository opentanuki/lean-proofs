"""Forward substitution for the exterior algebra on four generators."""


def supported(circuit, name):
    if name != "exteriorAlgebraInverse" or circuit.values != {"n": 4}:
        return False
    program = circuit.program
    return (len(program.inputs) == 1 and len(program.inputs[0]) == 16 and len(program.outputs) == 16
            and circuit.record["nonvanishing"]["polynomials"] == [program.inputs[0][0]]
            and [line.args[-1] for line in program.lines if line.divides] == [program.inputs[0][0]] * 16)


def entry(o, i):
    j = o ^ i
    if i & j:
        return 0, j
    count = sum(1 for a in range(4) for b in range(a) if i & (1 << a) and j & (1 << b))
    return (-1) ** count, j


def residual(o):
    if o == 0:
        return "1"
    result = ""
    for i in range(1, 16):
        w, j = entry(o, i)
        if w:
            sign = (" - " if w > 0 else " + ") if result else ("-" if w > 0 else "")
            result += sign + f"(x {i} * y {j})"
    return result


def lemmas(wrap):
    table = ["![" + ", ".join(f"({v}, {j})" for v, j in (entry(o, i) for i in range(16))) + "]"
             for o in range(16)]
    return [
        "private def routing : Fin 16 → Fin 16 → ℤ × Fin 16 :=",
        wrap("  ![" + ", ".join(table) + "]", 4),
        "",
        "private def residual (F : Type*) [Field F] (x y : Fin 16 → F) : Fin 16 → F :=",
        wrap("  ![" + ", ".join(residual(o) for o in range(16)) + "]", 4),
        "",
        "private theorem recurrence (F : Type*) [Field F] (x : Fin 16 → F) (o : Fin 16) :",
        "    program F x o = residual F x (program F x) o / x 0 := by",
        "  fin_cases o <;> rfl",
        "",
        "set_option maxHeartbeats 4000000 in",
        "private theorem coefficients (R : Type*) [Field R] (i j o : Fin 16) :",
        "    structureTensor (ExteriorAlgebras.basis 4 R) i j o =",
        "      if (routing o i).2 = j then ((routing o i).1 : R) else 0 := by",
        "  have h : ∀ i j o : Fin 16,",
        "      (if (i : ℕ) &&& (j : ℕ) = 0 ∧ (i : ℕ) ||| (j : ℕ) = o then",
        "        (-1 : ℤ) ^ (Finset.univ.filter fun st : Fin 4 × Fin 4 =>",
        "          st.2 < st.1 ∧ (i : ℕ).testBit st.1 ∧ (j : ℕ).testBit st.2).card else 0) =",
        "        if (routing o i).2 = j then (routing o i).1 else 0 := by decide +kernel",
        "  rw [ExteriorAlgebras.structureTensor_basis, ExteriorAlgebras.tensor]",
        "  simpa only [apply_ite, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero] using",
        "    congrArg (fun t : ℤ => (t : R)) (h i j o)",
        "",
        "set_option maxHeartbeats 4000000 in",
        "private theorem product_row (R F : Type*) [Field R] [Field F] [Algebra R F]",
        "    (x y : Fin 16 → F) (o : Fin 16) :",
        "    (∑ i : Fin 16, ∑ j : Fin 16, algebraMap R F",
        "      (structureTensor (ExteriorAlgebras.basis 4 R) i j o) * x i * y j) =",
        "    x 0 * y o - residual F x y o + (if o = 0 then 1 else 0) := by",
        "  simp only [coefficients, apply_ite (algebraMap R F), map_zero, map_intCast,",
        "    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]",
        "  fin_cases o <;> simp +decide [routing, residual, Fin.sum_univ_succ] <;> ring",
        "",
    ]


def proof(ring):
    return f"""  have he (o : Fin 16) : (ExteriorAlgebras.basis 4 {ring}).repr 1 o =
      if o = 0 then 1 else 0 := by
    change (StructAlg.basis 0 : ExteriorAlgebras 4 {ring}) o = _
    simp [StructAlg.basis_apply, eq_comm]
  have key : exteriorAlgebraInverse 4 {ring} = program (RatFun 16 {ring}) (vars 16 {ring}) := by
    refine inverseRational_eq_of_mul (ExteriorAlgebras.basis 4 {ring}) _ fun o => ?_
    change Fin 16 at o
    refine Eq.trans (product_row {ring} (RatFun 16 {ring}) (vars 16 {ring})
      (program (RatFun 16 {ring}) (vars 16 {ring})) o) ?_
    rw [he, recurrence _ _ o, mul_div_cancel₀ _ (nonvanishing {ring})]
    by_cases h : o = 0 <;> simp [h]
  exact (congrFun key k).symm""".splitlines()
