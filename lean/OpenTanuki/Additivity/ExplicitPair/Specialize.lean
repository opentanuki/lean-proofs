import OpenTanuki.Additivity.ExplicitPair.CoreSystem
import OpenTanuki.Additivity.ExplicitPair.IntegerPoint
import OpenTanuki.Algebra.Specialization
import OpenTanuki.Algebra.HermannBound.Certificate

/-!
# The explicit pair: assertion 1 at the integer parameters

The core entries of the explicit pair are the integers `(x s i h)_d = B_c^{E_c^{a(i, s, d, h)}}`,
where `a(i, s, d, h) = 53 (2 ∑_{l < i} n_l + s n_i + d) + h` numbers the entries injectively. The
radix exponent and base are `E_c = 3 J + 1` and `B_c = 2 (J H_c)^J + 1`, with the exponent bound
`J = 2^{4^{2000}}` and the coefficient bound `H_c = 100 · 53 · 47^13`. So the core entries form
the radix point `z_v = B^{E^{ι v}}` of the specialization lemma of
`OpenTanuki.Algebra.Specialization`, with numbering `ι = a`, degree bound `δ = 3`, height bound
`H = H_c` and `v = 2000` unknowns (`explicitParams_x_eq_radixPoint`).

Assertion 1 then transfers from generic core entries to these integers. Suppose some modified
core at the integer parameters had complex rank at most `26`. Its maps and a decomposition of
length `26` form a complex zero of the core system of `OpenTanuki.Additivity.ExplicitPair.CoreSystem`
at the radix point. The core system has `1419 ≤ 2000` unknowns, degree at most `3` in them,
coefficients of degree at most `3` in each core entry, and coefficient norms at most
`2040 ≤ H_c`. Hermann's degree bound for certificates of the unit ideal
(`OpenTanuki.effectiveCertificateBound`) and the specialization lemma at `J = 2^{4^v}` then give a
zero of the same system over the algebraic closure `F` of `ℚ(z)`. That zero is a modified core
with generic core entries of rank at most `26` over `F`, against the generic form of
assertion 1. This is `Explicit.assertion₁_of_generic`.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open MvPolynomial OpenTanuki.Specialization

namespace Explicit

/-! ## The radix parameters -/

/-- The exponent bound `radixJ v` is the exponent bound `2^{4^v}` of the specialization lemma. -/
theorem radixJ_eq_exponentBound (v : ℕ) : radixJ v = exponentBound v := rfl

/-- The radix exponent `radixE δ v` is the radix exponent `δ J + 1` of the specialization lemma
at `J = 2^{4^v}`. -/
theorem radixE_eq_radixExp (δ v : ℕ) : radixE δ v = radixExp δ (exponentBound v) := rfl

/-- The radix base `radixB v H` is the radix base `2 (J H)^J + 1` of the specialization lemma at
`J = 2^{4^v}`. -/
theorem radixB_eq_radixBase (v H : ℕ) : radixB v H = radixBase (exponentBound v) H := rfl

/-- The radix exponent of the cores is `E_c = 3 J + 1` with `J = 2^{4^{2000}}`. -/
theorem coreE_eq : coreE = radixExp 3 (exponentBound 2000) := radixE_eq_radixExp 3 2000

/-- The radix base of the cores is `B_c = 2 (J H_c)^J + 1` with `J = 2^{4^{2000}}`. -/
theorem coreB_eq : coreB = radixBase (exponentBound 2000) coreHeight :=
  radixB_eq_radixBase 2000 coreHeight

/-- The numbering `a(i, s, d, h)` of the core entries, as a function of the entry `(s, i, h, d)`. -/
def coreVarIndex (v : explicitShape.CoreVar) : ℕ := coreIndex v.2.1 v.1 v.2.2.2 v.2.2.1

/-- Distinct core entries get distinct numbers. -/
theorem coreVarIndex_injective : Function.Injective coreVarIndex := by
  rintro ⟨s, i, h, d⟩ ⟨s', i', h', d'⟩ e
  have hh : (h : ℕ) < 53 := h.2
  have hh' : (h' : ℕ) < 53 := h'.2
  obtain ⟨rfl, rfl, hd, hh⟩ := coreIndex_inj d.2 d'.2 hh hh' e
  obtain rfl : d = d' := Fin.ext hd
  obtain rfl : h = h' := Fin.ext hh
  rfl

/-- The core entries of the explicit pair form the radix point of the specialization lemma with
numbering `a(i, s, d, h)`, degree bound `3`, height bound `H_c` and `2000` unknowns. -/
theorem explicitParams_x_eq_radixPoint (s : Fin 2) (i : Fin 3) (h : Fin explicitShape.q)
    (d : Fin (explicitShape.n i)) :
    explicitParams.x s i h d = radixPoint (radixExp 3 (exponentBound 2000))
      (radixBase (exponentBound 2000) coreHeight) coreVarIndex ⟨s, i, h, d⟩ := by
  rw [← coreE_eq, ← coreB_eq]
  rfl

/-- The coefficient bound `2040` of the core system is at most `H_c`. -/
theorem coreSystem_height_le : 2040 ≤ coreHeight := by
  unfold coreHeight
  norm_num

/-! ## The transfer of assertion 1 -/

/-- Assertion 1 at the integer parameters follows from its generic form. Suppose that over the
algebraic closure `F` of `ℚ(z)`, every modified core with generic core entries and arbitrary maps
over `F` has rank at least `27`. Then at the integer parameters every modified core of either
side, with arbitrary complex maps, has complex rank at least `27`. -/
theorem assertion₁_of_generic (h : GenericAssertion₁) : Assertion₁ := by
  intro s L₀ L₁ L₂
  by_contra hlt
  have h26 : tensorRank (modifiedCore s L₀ L₁ L₂) ≤ 26 := by omega
  have hint : ∃ w : explicitShape.CoreUnknown 26 → ℂ, ∀ p,
      aeval w (map (eval (radixPoint (radixExp 3 (exponentBound 2000))
        (radixBase (exponentBound 2000) coreHeight) coreVarIndex))
          (explicitShape.coreSystem 26 s p)) = 0 := by
    refine (Shape.exists_aeval_coreSystem_eq_zero_iff _ (P := explicitParamsIn ℂ)
      (fun s i h d => ?_) s).mpr ⟨L₀, L₁, L₂, h26⟩
    change ((explicitParams.x s i h d : ℤ) : ℂ) = _
    rw [explicitParams_x_eq_radixPoint]
  have hno : ¬ ∃ w : explicitShape.CoreUnknown 26 → RatFuncClosure ℚ explicitShape.CoreVar,
      ∀ p, eval w (map (genericEmbedding explicitShape.CoreVar)
        (explicitShape.coreSystem 26 s p)) = 0 := by
    intro hw
    obtain ⟨L₀', L₁', L₂', hr⟩ := (Shape.exists_eval_map_coreSystem_eq_zero_iff
      (genericEmbedding explicitShape.CoreVar) (P := genericParams)
      (fun s i h d => by rw [genericEmbedding_X]; rfl) s).mp hw
    exact absurd ((h s L₀' L₁' L₂').trans hr) (by norm_num)
  exact not_exists_common_zero_exponentBound_generic effectiveCertificateBound
    (explicitShape.coreSystem 26 s) (d := 3) (v := 2000) (δ := 3) (H := coreHeight)
    (fun p => Shape.coreSystem_totalDegree_le _ _ s p) le_rfl
    (fun p α i => Shape.coreSystem_degreeOf_coeff_le _ _ s p α i)
    (fun p α => (Shape.coreSystem_l1Norm_coeff_le _ _ s p α).trans coreSystem_height_le)
    one_le_coreHeight (card_coreUnknown.le.trans (by norm_num)) (by norm_num) hno coreVarIndex
    coreVarIndex_injective ℂ hint

end Explicit

/-- The main theorem, conditional on the generic form of assertion 1 and on assertion 2. Suppose
that every modified core with generic core entries has rank at least `27` over the algebraic
closure of `ℚ(z)`, and that every residual tensor of either side with complex rank at most `26`
maps legwise to a modified core. Then over each of `ℚ`, `ℝ` and `ℂ`, each integer tensor `T_s` has
rank in `[2056, 2069]`, their direct sum has rank in `[4085, 4111]`, and
`R(T₁ ⊕ T₂) ≤ 4111 < 4112 ≤ R(T₁) + R(T₂)`. -/
theorem explicitTensor_main_of_generic₁ (h₁ : Explicit.GenericAssertion₁)
    (h₂ : Explicit.Assertion₂) :
    (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ≤ 2069) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ≤
          4111) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℚ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℚ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℝ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℝ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℂ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℂ))) :=
  explicitTensor_main_of_assertions (Explicit.assertion₁_of_generic h₁) h₂

end OpenTanuki.Additivity.ExplicitPair
