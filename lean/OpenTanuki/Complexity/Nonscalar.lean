import OpenTanuki.Complexity.Division

/-! The nonscalar cost of a rational straight-line program. Products with a scalar factor
and divisions by a scalar can be expressed by the free scalar instructions without changing
the formal rational values of any wire. -/

namespace OpenTanuki.StraightLine.Division

variable {F : Type*} [Field F] {n m d : ℕ}

private noncomputable def Instr.normalizeScalars {K : Type*} [Field K] [Algebra F K]
    (v : Fin m → K) (ins : Instr F m) : Instr F m := by
  classical
  exact match ins with
  | .base (.mul i j) =>
    if h : ∃ c : F, algebraMap F K c = v i then .base (.smul h.choose j)
    else if h : ∃ c : F, algebraMap F K c = v j then .base (.smul h.choose i)
    else ins
  | .div i j =>
    if h : ∃ c : F, algebraMap F K c = v j then .base (.smul h.choose⁻¹ i) else ins
  | .inv j =>
    if h : ∃ c : F, algebraMap F K c = v j then .base (.const h.choose⁻¹) else ins
  | .base _ => ins

private theorem Instr.eval_normalizeScalars {K : Type*} [Field K] [Algebra F K]
    (v : Fin m → K) (ins : Instr F m) :
    (ins.normalizeScalars v).eval v = ins.eval v := by
  classical
  cases ins with
  | base b =>
    cases b <;> try rfl
    case mul i j =>
      simp only [Instr.normalizeScalars]
      split_ifs with hi hj
      · change hi.choose • v j = v i * v j
        rw [Algebra.smul_def, hi.choose_spec]
      · change hj.choose • v i = v i * v j
        rw [Algebra.smul_def, hj.choose_spec, mul_comm]
      · rfl
  | div i j =>
    simp only [Instr.normalizeScalars]
    split_ifs with h
    · change h.choose⁻¹ • v i = v i / v j
      rw [Algebra.smul_def, map_inv₀, h.choose_spec, div_eq_mul_inv, mul_comm]
    · rfl
  | inv j =>
    simp only [Instr.normalizeScalars]
    split_ifs with h
    · change algebraMap F K h.choose⁻¹ = (v j)⁻¹
      rw [map_inv₀, h.choose_spec]
    · rfl

private theorem Instr.defined_normalizeScalars {K : Type*} [Field K] [Algebra F K]
    {v : Fin m → K} {ins : Instr F m} (h : ins.Defined v) :
    (ins.normalizeScalars v).Defined v := by
  classical
  cases ins with
  | base b =>
    cases b <;> try trivial
    simp only [Instr.normalizeScalars]
    split_ifs <;> trivial
  | div i j =>
    simp only [Instr.normalizeScalars]
    split_ifs
    · trivial
    · exact h
  | inv j =>
    simp only [Instr.normalizeScalars]
    split_ifs
    · trivial
    · exact h

/-- Replace scalar products, quotients, and inverses by free scalar instructions. -/
noncomputable def Program.normalizeScalars : {m : ℕ} → Program F n m → Program F n m
  | _, .input => .input
  | _, .step P ins => .step P.normalizeScalars (ins.normalizeScalars (P.run (vars n F)))

/-- The number of products with two nonscalar factors and divisions by a nonscalar. -/
noncomputable def Program.nonscalarCost (P : Program F n m) : ℕ :=
  P.normalizeScalars.cost Costs.multiplicative

theorem Program.run_normalizeScalars (P : Program F n m) :
    P.normalizeScalars.run (vars n F) = P.run (vars n F) := by
  induction P with
  | input => rfl
  | step P ins ih =>
    simp only [Program.normalizeScalars, Program.run, ih, Instr.eval_normalizeScalars]

theorem Program.defined_normalizeScalars {P : Program F n m} (h : P.Defined (vars n F)) :
    P.normalizeScalars.Defined (vars n F) := by
  induction P with
  | input => trivial
  | step P ins ih =>
    exact ⟨ih h.1, P.run_normalizeScalars.symm ▸ Instr.defined_normalizeScalars h.2⟩

/-- Scalar normalization preserves the computed rational functions. -/
theorem Program.Computes.normalizeScalars {P : Program F n m} {outs : Fin d → Fin m}
    {f : Fin d → RatFun n F} (h : P.Computes outs f) :
    P.normalizeScalars.Computes outs f :=
  ⟨P.defined_normalizeScalars h.1, fun i => by rw [P.run_normalizeScalars]; exact h.2 i⟩

end OpenTanuki.StraightLine.Division
