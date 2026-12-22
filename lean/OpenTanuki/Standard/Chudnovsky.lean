import OpenTanuki.Algebra.Interpolation
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Consequences.Nonspecial
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import Mathlib.FieldTheory.Finite.GaloisField

/-! Chudnovsky–Chudnovsky interpolation on a function field. Residue evaluation at a target
place and at a set of rational places yields a multiplication algorithm. Riemann–Roch and
approximation provide a divisor with the evaluation properties when the function field has
enough rational places. -/

namespace OpenTanuki

open TauCeti AlgebraicGeometry Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem riemannRochSpace_le_integers (P : Place k K) (D : Divisor k K)
    (hD : D.coeff P = 0) (x : riemannRochSpace D) : (x : K) ∈ P.integers := by
  by_cases hx : (x : K) = 0
  · rw [hx]
    exact P.integers.zero_mem
  · apply P.mem_integers_iff_ord_nonneg.mpr
    have h := (mem_riemannRochSpace_iff_neg_le_ord hx).mp x.property P
    simpa only [hD, neg_zero] using h

private noncomputable def residueAlgHom (P : Place k K) : P.integers →ₐ[k] P.ResidueField :=
  { IsLocalRing.residue P.integers with
    commutes' := fun c => (P.algebraMap_residueField c).symm }

/-- Evaluation of a Riemann–Roch space at a place outside the support of its divisor. -/
noncomputable def placeEvaluation (P : Place k K) (D : Divisor k K) (hD : D.coeff P = 0) :
    riemannRochSpace D →ₗ[k] P.ResidueField := by
  let includeFunctions : riemannRochSpace D →ₗ[k] P.integers :=
    { toFun := fun x => ⟨x, riemannRochSpace_le_integers P D hD x⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun c x => Subtype.ext (by
        change (c • (x : K)) = ((c • (⟨x, riemannRochSpace_le_integers P D hD x⟩ :
          P.integers) : P.integers) : K)
        rw [Algebra.smul_def, Algebra.smul_def]
        change _ = ((algebraMap k P.integers c : P.integers) : K) * (x : K)
        rw [P.coe_algebraMap_constants]) }
  exact (residueAlgHom P).toLinearMap.comp includeFunctions

theorem placeEvaluation_mul (P : Place k K) {D E : Divisor k K}
    (hD : D.coeff P = 0) (hE : E.coeff P = 0)
    (x : riemannRochSpace D) (y : riemannRochSpace E) :
    placeEvaluation P (D + E) (by rw [WeilDivisor.coeff_add, hD, hE, add_zero])
      ⟨(x : K) * (y : K), mul_mem_riemannRochSpace_add x.property y.property⟩ =
      placeEvaluation P D hD x * placeEvaluation P E hE y :=
  map_mul (residueAlgHom P) ⟨x, riemannRochSpace_le_integers P D hD x⟩
    ⟨y, riemannRochSpace_le_integers P E hE y⟩

private theorem placeEvaluation_eq_zero_iff_ord_pos (P : Place k K) {D : Divisor k K}
    (hD : D.coeff P = 0) (x : riemannRochSpace D) (hx : (x : K) ≠ 0) :
    placeEvaluation P D hD x = 0 ↔ 0 < P.ord (x : K) :=
  P.residue_eq_zero_iff_ord_pos (f := ⟨x, riemannRochSpace_le_integers P D hD x⟩) hx

/-- The kernel of evaluation at a regular place consists of the functions vanishing there. -/
theorem placeEvaluation_eq_zero_iff (P : Place k K) {D : Divisor k K}
    (hD : D.coeff P = 0) (x : riemannRochSpace D) :
    placeEvaluation P D hD x = 0 ↔ (x : K) ∈ riemannRochSpace (D - WeilDivisor.ofPoint P) := by
  by_cases hx : (x : K) = 0
  · have hx' : x = 0 := Subtype.ext hx
    simp only [hx', map_zero, Submodule.coe_zero, Submodule.zero_mem]
  · rw [placeEvaluation_eq_zero_iff_ord_pos P hD x hx, mem_riemannRochSpace_iff_neg_le_ord hx]
    constructor
    · intro hp Q
      rcases eq_or_ne Q P with rfl | hQ
      · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self, hD]
        omega
      · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero]
        exact (mem_riemannRochSpace_iff_neg_le_ord hx).mp x.property Q
    · intro h
      have hp := h P
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self, hD] at hp
      omega

private theorem placeEvaluation_injective_of_dim_sub_eq_zero (hF : IsFunctionField k K)
    (P : Place k K) {D : Divisor k K} (hD : D.coeff P = 0)
    (hz : Divisor.dim (D - WeilDivisor.ofPoint P) = 0) :
    Function.Injective (placeEvaluation P D hD) := by
  have hz' := (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF _).mp hz
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hh := (placeEvaluation_eq_zero_iff P hD x).mp (LinearMap.mem_ker.mp hx)
  rw [hz'] at hh
  exact (Submodule.mem_bot k).mpr (Subtype.ext ((Submodule.mem_bot k).mp hh))

/-- The Riemann–Roch inequality makes target evaluation surjective in degree
`deg P + g - 1` when the evaluation kernel has dimension zero. -/
theorem placeEvaluation_surjective_of_dim_sub_eq_zero (hF : IsFunctionField k K)
    (P : Place k K) {D : Divisor k K} (hD : D.coeff P = 0)
    (hdeg : Divisor.degree D = (P.degree : ℤ) + genus k K - 1)
    (hz : Divisor.dim (D - WeilDivisor.ofPoint P) = 0) :
    Function.Surjective (placeEvaluation P D hD) := by
  have := Place.finiteDimensional_residueField P hF
  have hi := placeEvaluation_injective_of_dim_sub_eq_zero hF P hD hz
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← (LinearEquiv.ofInjective _ hi).finrank_eq]
  apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
  have h := Divisor.degree_add_one_sub_genus_le_dim hF D
  rw [hdeg] at h
  rw [← Divisor.dim_def, ← P.degree_eq_finrank]
  omega

private noncomputable def rationalEvaluations (T : Finset (Place k K))
    (hT : ∀ P ∈ T, P.degree = 1) (D : Divisor k K) (hD : ∀ P ∈ T, D.coeff P = 0) :
    riemannRochSpace D →ₗ[k] (T → k) :=
  LinearMap.pi fun P : T =>
    ((Place.residueFieldEquivOfDegreeEqOne P.val (hT P P.property)).symm.toLinearEquiv.toLinearMap).comp
      (placeEvaluation P.val D (hD P P.property))

private theorem degree_rationalPlaces (T : Finset (Place k K))
    (hT : ∀ P ∈ T, P.degree = 1) :
    Divisor.degree (WeilDivisor.ofFinset T : Divisor k K) = T.card := by
  classical
  rw [WeilDivisor.ofFinset_eq_sum, map_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun P hP => by
    rw [Divisor.degree_ofPoint, hT P hP]

private theorem rationalEvaluations_injective_of_degree_lt (hF : IsFunctionField k K)
    (T : Finset (Place k K)) (hT : ∀ P ∈ T, P.degree = 1)
    (D : Divisor k K) (hD : ∀ P ∈ T, D.coeff P = 0)
    (hdeg : Divisor.degree D < (T.card : ℤ)) :
    Function.Injective (rationalEvaluations T hT D hD) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have h0 : rationalEvaluations T hT D hD x = 0 := LinearMap.mem_ker.mp hx
  apply (Submodule.mem_bot k).mpr
  by_contra hx0
  have hne : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hsub : (x : K) ∈ riemannRochSpace (D - WeilDivisor.ofFinset T) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hne]
    intro P
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofFinset]
    by_cases hp : P ∈ T
    · have hev := congrFun h0 (⟨P, hp⟩ : T)
      change (P.residueFieldEquivOfDegreeEqOne (hT P hp)).symm
        (placeEvaluation P D (hD P hp) x) = 0 at hev
      have hev' : placeEvaluation P D (hD P hp) x = 0 :=
        (P.residueFieldEquivOfDegreeEqOne (hT P hp)).symm.injective (by rwa [map_zero])
      have hord := (placeEvaluation_eq_zero_iff_ord_pos P (hD P hp) x hne).mp hev'
      simp only [hp, ↓reduceIte, hD P hp]
      omega
    · simp only [hp, ↓reduceIte, sub_zero]
      exact (mem_riemannRochSpace_iff_neg_le_ord hne).mp x.property P
  have hneg : Divisor.degree (D - WeilDivisor.ofFinset T) < 0 := by
    rw [Divisor.degree_sub, degree_rationalPlaces T hT]
    omega
  rw [riemannRochSpace_eq_bot_of_degree_neg hF hneg] at hsub
  exact hne ((Submodule.mem_bot k).mp hsub)

/-- Rational places suffice for interpolation if their number exceeds twice the divisor degree.
The rank bound is the dimension of the product Riemann–Roch space. -/
theorem chudnovsky_rank_le_dim (hF : IsFunctionField k K)
    (Q : Place k K) (T : Finset (Place k K)) (D : Divisor k K)
    (hT : ∀ P ∈ T, P.degree = 1) (hDQ : D.coeff Q = 0) (hDT : ∀ P ∈ T, D.coeff P = 0)
    (hcount : 2 * Divisor.degree D < (T.card : ℤ))
    (hsurj : Function.Surjective (placeEvaluation Q D hDQ)) :
    let _ : Module.Finite k Q.ResidueField := Place.finiteDimensional_residueField Q hF
    algebraRank k Q.ResidueField ≤ Divisor.dim (D + D) := by
  have := Place.finiteDimensional_residueField Q hF
  have := finiteDimensional_riemannRochSpace hF (D + D)
  have hDQ₂ : (D + D).coeff Q = 0 := by rw [WeilDivisor.coeff_add, hDQ, add_zero]
  have hDT₂ (P : Place k K) (hP : P ∈ T) : (D + D).coeff P = 0 := by
    rw [WeilDivisor.coeff_add, hDT P hP, add_zero]
  have hdeg : Divisor.degree (D + D) < (T.card : ℤ) := by rw [Divisor.degree_add]; omega
  apply algebraRank_le_finrank_of_scalar_interpolation (riemannRochSpace D) (riemannRochSpace (D + D))
    (fun x y => mul_mem_riemannRochSpace_add x.property y.property)
    (placeEvaluation Q D hDQ) (placeEvaluation Q (D + D) hDQ₂)
    (rationalEvaluations T hT D hDT) (rationalEvaluations T hT (D + D) hDT₂) hsurj
    (rationalEvaluations_injective_of_degree_lt hF T hT _ hDT₂ hdeg)
  · exact placeEvaluation_mul Q hDQ hDQ
  · intro x y
    funext i
    change (i.val.residueFieldEquivOfDegreeEqOne (hT i i.property)).symm _ =
      (i.val.residueFieldEquivOfDegreeEqOne (hT i i.property)).symm _ *
      (i.val.residueFieldEquivOfDegreeEqOne (hT i i.property)).symm _
    rw [placeEvaluation_mul i.val (hDT i i.property) (hDT i i.property), map_mul]

private theorem exists_chudnovsky_divisor (hF : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (Q : Place k K) (T : Finset (Place k K)) (hT : ∀ P ∈ T, P.degree = 1)
    (hsize : genus k K < T.card) :
    ∃ D : Divisor k K, Divisor.degree D = (Q.degree : ℤ) + genus k K - 1 ∧
      D.coeff Q = 0 ∧ (∀ P ∈ T, D.coeff P = 0) ∧ Divisor.dim (D - WeilDivisor.ofPoint Q) = 0 := by
  classical
  have ht : (genus k K : ℕ∞) ≤ (T : Set (Place k K)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hsize.le
  obtain ⟨B, _, _, hBdeg, hBdim, _⟩ := Divisor.exists_degree_eq_genus_dim_eq_one hF hex hT ht
  have hsum : ∑ P ∈ T, (P.degree : ℤ) = T.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun P hP => by rw [hT P hP]
  obtain ⟨P, hP, hlt⟩ := Divisor.exists_mem_dim_sub_ofPoint_lt hF (D := B) (T := T) (by omega)
    (by
      rw [hsum, hBdeg, hBdim, isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex]
      omega)
  let E := B - WeilDivisor.ofPoint P + WeilDivisor.ofPoint Q
  obtain ⟨u, hu₀, hu⟩ := Place.exists_ne_zero_forall_mem_ord_eq (insert Q T) E.coeff
  let z := Units.mk0 u hu₀
  let D := E - Divisor.principal hF z
  have hDsupport (X : Place k K) (hX : X ∈ insert Q T) : D.coeff X = 0 := by
    change (E - Divisor.principal hF z).coeff X = 0
    rw [WeilDivisor.coeff_sub, Divisor.coeff_principal]
    change E.coeff X - X.ord u = 0
    rw [hu X hX, sub_self]
  have hDdeg : Divisor.degree D = (Q.degree : ℤ) + genus k K - 1 := by
    change Divisor.degree (B - WeilDivisor.ofPoint P + WeilDivisor.ofPoint Q -
      Divisor.principal hF z) = _
    rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_sub, Divisor.degree_ofPoint,
      Divisor.degree_ofPoint, Divisor.degree_principal, hBdeg, hT P hP]
    omega
  refine ⟨D, hDdeg, hDsupport Q (Finset.mem_insert_self _ _),
    fun X hX => hDsupport X (Finset.mem_insert_of_mem hX), ?_⟩
  have heq : D - WeilDivisor.ofPoint Q =
      (B - WeilDivisor.ofPoint P) - Divisor.principal hF z := by
    dsimp only [D, E]
    abel
  rw [heq, Divisor.dim_sub_principal]
  omega

/-- The Chudnovsky–Chudnovsky bound `2n + g - 1` for the degree-`n` residue extension
of a function field of genus `g` with more than `2n + 2g - 2` rational places. -/
theorem chudnovsky_chudnovsky (hF : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (Q : Place k K) (T : Finset (Place k K)) (hT : ∀ P ∈ T, P.degree = 1)
    (hcount : 2 * (Q.degree : ℤ) + 2 * (genus k K : ℤ) - 2 < T.card) :
    let _ : Module.Finite k Q.ResidueField := Place.finiteDimensional_residueField Q hF
    algebraRank k Q.ResidueField ≤ 2 * Q.degree + genus k K - 1 := by
  have := Place.finiteDimensional_residueField Q hF
  have hQ := Q.one_le_degree
  obtain ⟨D, hDdeg, hDQ, hDT, hdim⟩ := exists_chudnovsky_divisor hF hex Q T hT (by omega)
  have h := chudnovsky_rank_le_dim hF Q T D hT hDQ hDT (by rw [hDdeg]; omega)
    (placeEvaluation_surjective_of_dim_sub_eq_zero hF Q hDQ hDdeg hdim)
  have hdim₂ := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hF hex (D := D + D) (by rw [Divisor.degree_add, hDdeg]; omega)
  rw [Divisor.degree_add, hDdeg] at hdim₂
  omega

private theorem isSplittingField_finiteExtension [Finite k] (A : Type*) [Field A] [Algebra k A]
    [Module.Finite k A] :
    IsSplittingField k A (X ^ Nat.card k ^ Module.finrank k A - X) := by
  have : Finite A := Module.finite_of_finite k
  let _ := Fintype.ofFinite A
  rw [← Module.natCard_eq_pow_finrank, ← Fintype.card_eq_nat_card]
  exact FiniteField.isSplittingField_sub A k

/-- Over a finite constant field the bound applies to any extension of the target degree. -/
theorem chudnovsky_chudnovsky_finiteField [Finite k] {L : Type*} [Field L] [Algebra k L]
    [Module.Finite k L] (hF : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (Q : Place k K) (T : Finset (Place k K)) (hT : ∀ P ∈ T, P.degree = 1)
    (hL : Module.finrank k L = Q.degree)
    (hcount : 2 * (Q.degree : ℤ) + 2 * (genus k K : ℤ) - 2 < T.card) :
    algebraRank k L ≤ 2 * Module.finrank k L + genus k K - 1 := by
  have := Place.finiteDimensional_residueField Q hF
  let p : Polynomial k := Polynomial.X ^ Nat.card k ^ Q.degree - Polynomial.X
  have : IsSplittingField k Q.ResidueField p := by
    change IsSplittingField k Q.ResidueField (X ^ Nat.card k ^ Q.degree - X)
    rw [Q.degree_eq_finrank]
    exact isSplittingField_finiteExtension Q.ResidueField
  have : IsSplittingField k L p := by
    change IsSplittingField k L (X ^ Nat.card k ^ Q.degree - X)
    rw [← hL]
    exact isSplittingField_finiteExtension L
  let e : Q.ResidueField ≃ₐ[k] L :=
    (IsSplittingField.algEquiv Q.ResidueField p).trans (IsSplittingField.algEquiv L p).symm
  rw [algebraRank_congr e.toLinearEquiv (map_mul e), hL]
  exact chudnovsky_chudnovsky hF hex Q T hT hcount

end OpenTanuki
