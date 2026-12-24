import OpenTanuki.RepresentationTheory.Characters
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The Frobenius–Schur indicator is the trace of the transpose on invariant bilinear forms.
For an irreducible complex representation this space is either zero or one-dimensional, and the
indicator detects the symmetry of its nonzero forms. An invariant positive Hermitian form
relates the two nonzero signs to equivariant real and quaternionic structures. -/

namespace OpenTanuki.RepresentationTheory

open Module Representation LinearMap

section Bilinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V)

/-- Bilinear forms preserved by the given group action. -/
noncomputable abbrev invariantBilinearForms : Submodule k (V →ₗ[k] Module.Dual k V) :=
  Representation.invariants (k := k) (G := G) (V := V →ₗ[k] Module.Dual k V)
    (by exact ρ.linHom ρ.dual)

private theorem action_bilin_apply (g : G) (B : LinearMap.BilinForm k V) (x y : V) :
    (ρ.linHom ρ.dual) g B x y = B (ρ g⁻¹ x) (ρ g⁻¹ y) := rfl

/-- Invariance is equivalent to preservation when the action is applied to both arguments. -/
theorem mem_invariantBilinearForms (B : LinearMap.BilinForm k V) :
    B ∈ invariantBilinearForms ρ ↔ ∀ g x y, B (ρ g x) (ρ g y) = B x y := by
  constructor
  · intro h g x y
    have hh := LinearMap.congr_fun (LinearMap.congr_fun (h g⁻¹) x) y
    rw [action_bilin_apply, inv_inv] at hh
    exact hh
  · intro h g
    ext x y
    exact h g⁻¹ x y

/-- Swapping the arguments preserves the invariant forms. -/
noncomputable def invariantBilinearFlip : Module.End k (invariantBilinearForms ρ) :=
  ((LinearMap.BilinForm.flipHom (R := k) (M := V)).toLinearMap).restrict fun B h =>
    (mem_invariantBilinearForms ρ _).mpr fun g x y =>
      (mem_invariantBilinearForms ρ B).mp h g y x

@[simp] theorem invariantBilinearFlip_apply (B : invariantBilinearForms ρ) (x y : V) :
    (invariantBilinearFlip ρ B).1 x y = B.1 y x := rfl

@[simp] theorem invariantBilinearFlip_flip (B : invariantBilinearForms ρ) :
    invariantBilinearFlip ρ (invariantBilinearFlip ρ B) = B :=
  Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)

private lemma bilinBasis_repr {I : Type*} [Fintype I] [DecidableEq I]
    (b : Basis I k V) (B : LinearMap.BilinForm k V) (i j : I) :
    (b.linearMap b.dualBasis).repr B (i, j) = B (b j) (b i) := by
  rw [Basis.linearMap_repr_apply]
  change LinearMap.toMatrix b b.dualBasis B i j = _
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr]

private lemma bilinBasis_apply {I : Type*} [Fintype I] [DecidableEq I]
    (b : Basis I k V) (i j : I) (x y : V) :
    (b.linearMap b.dualBasis (i, j)) x y = b.repr x j * b.repr y i := by
  have h : b.linearMap b.dualBasis (i, j) = (b.coord j).smulRight (b.dualBasis i) := by
    apply b.ext
    intro q
    by_cases hq : j = q
    · subst q
      simp [Basis.linearMap_apply_apply]
    · simp [Basis.linearMap_apply_apply, hq]
  rw [h]
  simp only [LinearMap.smulRight_apply, Basis.coord_apply, LinearMap.smul_apply,
    Basis.dualBasis_apply, smul_eq_mul]

variable [FiniteDimensional k V]

/-- The trace of the group action on bilinear forms followed by the swap is the character at the
square of the inverse. -/
theorem trace_bilinearFlip_action (g : G) :
    LinearMap.trace k (LinearMap.BilinForm k V)
        ((LinearMap.BilinForm.flipHom (R := k) (M := V)).toLinearMap ∘ₗ (ρ.linHom ρ.dual) g) =
      ρ.character (g⁻¹ * g⁻¹) := by
  classical
  let b := Module.finBasis k V
  let B := b.linearMap b.dualBasis
  change _ = LinearMap.trace k V (ρ (g⁻¹ * g⁻¹))
  rw [LinearMap.trace_eq_matrix_trace k B, LinearMap.trace_eq_matrix_trace k b, map_mul,
    LinearMap.toMatrix_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.toMatrix_apply, bilinBasis_repr]
  change (ρ.linHom ρ.dual) g (b.linearMap b.dualBasis (i, j)) (b i) (b j) = _
  rw [action_bilin_apply, bilinBasis_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    mul_comm]

end Bilinear

section Average

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
variable [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

/-- The indicator is the trace of interchanging arguments on the space of invariant forms. -/
theorem frobeniusSchurIndicator_eq_trace_flip :
    frobeniusSchurIndicator (characterClass ρ) =
      LinearMap.trace ℂ (invariantBilinearForms ρ) (invariantBilinearFlip ρ) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    rw [Fintype.card_eq_nat_card]
    exact NeZero.ne _
  let _ := invertibleOfNonzero hcard
  let S := invariantBilinearForms ρ
  let R := ρ.linHom ρ.dual
  let f := (LinearMap.BilinForm.flipHom (R := ℂ) (M := V)).toLinearMap
  let p : LinearMap.BilinForm ℂ V →ₗ[ℂ] S := (R.averageMap).codRestrict S R.averageMap_invariant
  have hp : p ∘ₗ S.subtype = LinearMap.id := by
    ext B : 1
    exact Subtype.ext (R.averageMap_id B.1 B.2)
  have hcomp : S.subtype ∘ₗ (invariantBilinearFlip ρ ∘ₗ p) = f ∘ₗ R.averageMap := rfl
  have htrace : LinearMap.trace ℂ S (invariantBilinearFlip ρ) =
      LinearMap.trace ℂ (LinearMap.BilinForm ℂ V) (f ∘ₗ R.averageMap) := by
    have : Module.Free ℂ ↥S := Module.Free.of_divisionRing ℂ ↥S
    have : Module.Finite ℂ ↥S := Module.Finite.of_injective S.subtype Subtype.val_injective
    have ht := LinearMap.trace_comp_comm' (R := ℂ) (M := LinearMap.BilinForm ℂ V) (N := S)
      (by exact invariantBilinearFlip ρ ∘ₗ p) (by exact S.subtype)
    rw [← hcomp, ht, LinearMap.comp_assoc, hp, LinearMap.comp_id]
  rw [htrace]
  have haverage : R.averageMap = (Nat.card G : ℂ)⁻¹ • ∑ g : G, R g := by
    simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
      Representation.asAlgebraHom_of, invOf_eq_inv, Fintype.card_eq_nat_card]
  have hsum : f ∘ₗ (∑ g : G, R g) = ∑ g : G, f ∘ₗ R g :=
    map_sum (LinearMap.llcomp ℂ _ _ _ f) _ _
  rw [haverage, LinearMap.comp_smul, map_smul, smul_eq_mul, hsum, map_sum]
  simp_rw [f, R, trace_bilinearFlip_action]
  rw [frobeniusSchurIndicator]
  simp only [characterClass_mk]
  congr 1
  exact (Equiv.sum_comp (Equiv.inv G) fun g => ρ.character (g * g)).symm

end Average

section Irreducible

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]

omit [FiniteDimensional ℂ V] in
include ρ in
private theorem nontrivial_irreducible : Nontrivial V :=
  @Equiv.nontrivial _ _ ρ.asModuleEquiv.toEquiv.symm
    (IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule)

private noncomputable def equivDualOfInvariantBilinearForm
    (B : invariantBilinearForms ρ) (hB : B ≠ 0) : ρ.Equiv ρ.dual := by
  let F := invariantsEquivIntertwiningMap ρ ρ.dual B
  have hf : F ≠ 0 := by
    intro h
    apply hB
    apply (invariantsEquivIntertwiningMap ρ ρ.dual).injective
    rw [map_zero]
    exact h
  have hi : Function.Injective F := (IsIrreducible.injective_or_eq_zero F).resolve_right hf
  have hb : Function.Bijective F := by
    refine ⟨hi, ?_⟩
    exact (F.toLinearMap.linearEquivOfInjective hi Subspace.dual_finrank_eq.symm).surjective
  exact F.ofBijective hb

/-- Every nonzero invariant form of an irreducible complex representation is nondegenerate. -/
theorem nondegenerate_invariantBilinearForm
    (B : invariantBilinearForms ρ) (hB : B ≠ 0) : B.1.Nondegenerate := by
  exact LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
    (LinearMap.ker_eq_bot.mpr (equivDualOfInvariantBilinearForm ρ B hB).toLinearEquiv.injective)

private theorem finrank_invariantBilinearForms_of_ne_zero
    (B : invariantBilinearForms ρ) (hB : B ≠ 0) :
    Module.finrank ℂ (invariantBilinearForms ρ) = 1 := by
  let e := equivDualOfInvariantBilinearForm ρ B hB
  let c : IntertwiningMap ρ ρ.dual ≃ₗ[ℂ] IntertwiningMap ρ ρ :=
    { toFun := fun f => e.symm.toIntertwiningMap.comp f
      invFun := fun f => e.toIntertwiningMap.comp f
      left_inv := fun f => DFunLike.ext _ _ fun x => e.apply_symm_apply (f x)
      right_inv := fun f => DFunLike.ext _ _ fun x => e.symm_apply_apply (f x)
      map_add' := fun f g => by ext x; simp
      map_smul' := fun a f => by ext x; simp }
  rw [(invariantsEquivIntertwiningMap ρ ρ.dual).finrank_eq, c.finrank_eq]
  exact IsIrreducible.finrank_intertwiningMap_self ρ

variable [Fintype G]

/-- Transposing an invariant form multiplies it by the indicator. -/
theorem invariantBilinearFlip_eq_indicator_smul (B : invariantBilinearForms ρ) :
    invariantBilinearFlip ρ B = frobeniusSchurIndicator (characterClass ρ) • B := by
  by_cases hB : B = 0
  · rw [hB, map_zero, smul_zero]
  have hdim := finrank_invariantBilinearForms_of_ne_zero ρ B hB
  have hspan := (finrank_eq_one_iff_of_nonzero' B hB).mp hdim
  obtain ⟨c, hc⟩ := hspan (invariantBilinearFlip ρ B)
  have he : invariantBilinearFlip ρ = c • LinearMap.id := by
    apply LinearMap.ext
    intro A
    obtain ⟨a, rfl⟩ := hspan A
    rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, smul_smul, mul_comm]
  have ht : LinearMap.trace ℂ (invariantBilinearForms ρ) LinearMap.id = 1 := by
    have : Module.Free ℂ ↥(invariantBilinearForms ρ) :=
      Module.Free.of_divisionRing ℂ ↥(invariantBilinearForms ρ)
    exact (LinearMap.trace_id ℂ (invariantBilinearForms ρ)).trans
      ((congrArg (Nat.cast : ℕ → ℂ) hdim).trans Nat.cast_one)
  rw [frobeniusSchurIndicator_eq_trace_flip, he, map_smul, ht]
  simp [smul_eq_mul]

/-- The indicator is nonzero exactly when the representation admits a nonzero invariant form. -/
theorem indicator_ne_zero_iff_exists_invariantBilinearForm :
    frobeniusSchurIndicator (characterClass ρ) ≠ 0 ↔
      ∃ B : invariantBilinearForms ρ, B ≠ 0 := by
  constructor
  · intro h
    by_contra! hB
    apply h
    rw [frobeniusSchurIndicator_eq_trace_flip]
    have he : invariantBilinearFlip ρ = 0 := LinearMap.ext fun B => by simp only [hB B, map_zero]
    rw [he, map_zero]
  · rintro ⟨B, hB⟩ hz
    have h := invariantBilinearFlip_eq_indicator_smul ρ B
    rw [hz, zero_smul] at h
    exact hB (by rw [← invariantBilinearFlip_flip ρ B, h, map_zero])

/-- The indicator of an irreducible complex representation is zero, one, or minus one. -/
theorem frobeniusSchurIndicator_trichotomy :
    frobeniusSchurIndicator (characterClass ρ) = 0 ∨
      frobeniusSchurIndicator (characterClass ρ) = 1 ∨
      frobeniusSchurIndicator (characterClass ρ) = -1 := by
  let c := frobeniusSchurIndicator (characterClass ρ)
  change c = 0 ∨ c = 1 ∨ c = -1
  by_cases hz : c = 0
  · exact Or.inl hz
  right
  obtain ⟨B, hB⟩ := (indicator_ne_zero_iff_exists_invariantBilinearForm ρ).mp hz
  have h := invariantBilinearFlip_eq_indicator_smul ρ B
  change invariantBilinearFlip ρ B = c • B at h
  have hc : (c * c) • B = (1 : ℂ) • B := by
    rw [one_smul, ← smul_smul, ← h, ← map_smul, ← h, invariantBilinearFlip_flip]
  exact mul_self_eq_one_iff.mp (smul_left_injective ℂ (m := B) hB hc)

/-- The indicator is zero exactly when the representation is inequivalent to its dual. -/
theorem frobeniusSchurIndicator_eq_zero_iff :
    frobeniusSchurIndicator (characterClass ρ) = 0 ↔ IsEmpty (ρ.Equiv ρ.dual) := by
  rw [← not_ne_iff, indicator_ne_zero_iff_exists_invariantBilinearForm]
  constructor
  · intro h
    refine ⟨fun e => h ?_⟩
    let F := e.toIntertwiningMap
    refine ⟨(invariantsEquivIntertwiningMap ρ ρ.dual).symm F, ?_⟩
    intro hz
    have he : F = 0 := by
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using
        congrArg (invariantsEquivIntertwiningMap ρ ρ.dual) hz
    have := nontrivial_irreducible ρ
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    apply hx
    apply e.toLinearEquiv.injective
    change F x = F 0
    simp [he]
  · intro h ⟨B, hB⟩
    exact h.false (equivDualOfInvariantBilinearForm ρ B hB)

/-- The indicator gives the scalar relating the two orders of the arguments of an invariant form. -/
theorem invariantBilinearForm_swap (B : invariantBilinearForms ρ) (x y : V) :
    B.1 y x = frobeniusSchurIndicator (characterClass ρ) * B.1 x y :=
  congrArg (fun F : invariantBilinearForms ρ => F.1 x y)
    (invariantBilinearFlip_eq_indicator_smul ρ B)

omit [FiniteDimensional ℂ V] [Fintype G] in
private theorem invariantForm_ne_zero {B : LinearMap.BilinForm ℂ V} (h : B.Nondegenerate)
    (hInv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    (⟨B, (mem_invariantBilinearForms ρ B).mpr hInv⟩ : invariantBilinearForms ρ) ≠ 0 := by
  have := nontrivial_irreducible ρ
  exact fun hz => h.ne_zero (congrArg Subtype.val hz)

private theorem exists_invariantForm_of_indicator_ne_zero
    (h : frobeniusSchurIndicator (characterClass ρ) ≠ 0) :
    ∃ B : invariantBilinearForms ρ, B.1.Nondegenerate := by
  obtain ⟨B, hB⟩ := (indicator_ne_zero_iff_exists_invariantBilinearForm ρ).mp h
  exact ⟨B, nondegenerate_invariantBilinearForm ρ B hB⟩

/-- Indicator one is equivalent to a nondegenerate invariant symmetric bilinear form. -/
theorem frobeniusSchurIndicator_eq_one_iff :
    frobeniusSchurIndicator (characterClass ρ) = 1 ↔
      ∃ B : LinearMap.BilinForm ℂ V, B.Nondegenerate ∧ B.IsSymm ∧
        ∀ g x y, B (ρ g x) (ρ g y) = B x y := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := exists_invariantForm_of_indicator_ne_zero ρ (h ▸ one_ne_zero)
    refine ⟨B.1, hB, ⟨fun x y => ?_⟩, (mem_invariantBilinearForms ρ _).mp B.2⟩
    simpa only [h, one_mul] using invariantBilinearForm_swap ρ B y x
  · rintro ⟨B, hB, hSymm, hInv⟩
    let X : invariantBilinearForms ρ := ⟨B, (mem_invariantBilinearForms ρ B).mpr hInv⟩
    apply smul_left_injective ℂ (m := X) (invariantForm_ne_zero ρ hB hInv)
    change frobeniusSchurIndicator (characterClass ρ) • X = (1 : ℂ) • X
    rw [← invariantBilinearFlip_eq_indicator_smul, one_smul]
    exact Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => hSymm.eq y x)

/-- Indicator minus one is equivalent to a nondegenerate invariant alternating bilinear form. -/
theorem frobeniusSchurIndicator_eq_neg_one_iff :
    frobeniusSchurIndicator (characterClass ρ) = -1 ↔
      ∃ B : LinearMap.BilinForm ℂ V, B.Nondegenerate ∧ B.IsAlt ∧
        ∀ g x y, B (ρ g x) (ρ g y) = B x y := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := exists_invariantForm_of_indicator_ne_zero ρ (h ▸ neg_ne_zero.mpr one_ne_zero)
    refine ⟨B.1, hB, fun x => ?_, (mem_invariantBilinearForms ρ _).mp B.2⟩
    apply CharZero.eq_neg_self_iff.mp
    simpa only [h, neg_one_mul] using invariantBilinearForm_swap ρ B x x
  · rintro ⟨B, hB, hAlt, hInv⟩
    let X : invariantBilinearForms ρ := ⟨B, (mem_invariantBilinearForms ρ B).mpr hInv⟩
    apply smul_left_injective ℂ (m := X) (invariantForm_ne_zero ρ hB hInv)
    change frobeniusSchurIndicator (characterClass ρ) • X = (-1 : ℂ) • X
    rw [← invariantBilinearFlip_eq_indicator_smul]
    apply Subtype.ext
    apply LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change B y x = (-1 : ℂ) * B x y
    rw [neg_one_mul, hAlt.neg_eq]

end Irreducible

section Hermitian

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
variable [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

private def hermitianTerm (f : Module.Dual ℂ V) : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V where
  toFun x := star (f x) • f
  map_add' x y := by simp only [map_add, star_add, add_smul]
  map_smul' a x := by
    change star (f (a • x)) • f = star a • (star (f x) • f)
    rw [map_smul, smul_eq_mul, star_mul, smul_smul, mul_comm (star (f x))]

/-- The sum of the translates of the standard Hermitian form in a finite basis. -/
noncomputable def invariantHermitianForm : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V :=
  let b := Module.finBasis ℂ V
  ∑ g : G, ∑ i, hermitianTerm (b.coord i ∘ₗ ρ g)

/-- The form is the sum of the coordinate products of the translated vectors. -/
theorem invariantHermitianForm_apply (x y : V) :
    invariantHermitianForm ρ x y = ∑ g : G, ∑ i,
      star ((Module.finBasis ℂ V).repr (ρ g x) i) * (Module.finBasis ℂ V).repr (ρ g y) i := by
  simp only [invariantHermitianForm, LinearMap.sum_apply, hermitianTerm, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul]

/-- The Hermitian form is preserved by the group action. -/
theorem invariantHermitianForm_invariant (g : G) (x y : V) :
    invariantHermitianForm ρ (ρ g x) (ρ g y) = invariantHermitianForm ρ x y := by
  simp only [invariantHermitianForm_apply, ← Module.End.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulRight g) fun h => ∑ i,
    star ((Module.finBasis ℂ V).repr (ρ h x) i) * (Module.finBasis ℂ V).repr (ρ h y) i

/-- Interchanging the arguments of the invariant Hermitian form conjugates its value. -/
theorem invariantHermitianForm_conj (x y : V) :
    star (invariantHermitianForm ρ x y) = invariantHermitianForm ρ y x := by
  simp only [invariantHermitianForm_apply, star_sum, star_mul, star_star]

private theorem invariantHermitianForm_ofReal_re (x : V) :
    ((invariantHermitianForm ρ x x).re : ℂ) = invariantHermitianForm ρ x x :=
  Complex.conj_eq_iff_re.mp (invariantHermitianForm_conj ρ x x)

/-- The invariant Hermitian form is positive definite. -/
theorem invariantHermitianForm_pos {x : V} (hx : x ≠ 0) :
    0 < (invariantHermitianForm ρ x x).re := by
  let b := Module.finBasis ℂ V
  have hCoord : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply b.repr.injective
    ext i
    rw [h i, map_zero, Finsupp.zero_apply]
  obtain ⟨i, hi⟩ := hCoord
  rw [invariantHermitianForm_apply]
  have hNorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  simp only [hNorm, Complex.re_sum, Complex.ofReal_re]
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  refine ⟨1, Finset.mem_univ _, ?_⟩
  simp only [map_one, Module.End.one_apply]
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

private theorem invariantHermitianForm_bijective :
    Function.Bijective (invariantHermitianForm ρ) := by
  have hi : Function.Injective (invariantHermitianForm ρ) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x h
    by_contra hn
    have hh := invariantHermitianForm_pos ρ hn
    rw [h, LinearMap.zero_apply, Complex.zero_re] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  let b := Module.finBasis ℂ V
  let c : V ≃ₛₗ[starRingEnd ℂ] V :=
    (b.equivFun.trans (starLinearEquiv ℂ)).trans b.equivFun.symm
  let f : V →ₗ[ℂ] Module.Dual ℂ V := (invariantHermitianForm ρ).comp c.toLinearMap
  let e := f.linearEquivOfInjective (hi.comp c.injective) Subspace.dual_finrank_eq.symm
  refine ⟨hi, fun y => ?_⟩
  obtain ⟨x, hx⟩ := e.surjective y
  exact ⟨c x, hx⟩

private noncomputable def hermitianEquiv : V ≃ₛₗ[starRingEnd ℂ] Module.Dual ℂ V :=
  LinearEquiv.ofBijective (invariantHermitianForm ρ) (invariantHermitianForm_bijective ρ)

private theorem hermitianEquiv_intertwines (g : G) (x : V) :
    hermitianEquiv ρ (ρ g x) = ρ.dual g (hermitianEquiv ρ x) := by
  ext y
  change invariantHermitianForm ρ (ρ g x) y = invariantHermitianForm ρ x (ρ g⁻¹ y)
  nth_rw 1 [← show ρ g (ρ g⁻¹ y) = y by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]]
  exact invariantHermitianForm_invariant ρ g x (ρ g⁻¹ y)

end Hermitian

section ConjugateLinear

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
variable [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]

private theorem star_ofReal (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a

private noncomputable def conjLinearOfInvariantBilinearForm
    (B : invariantBilinearForms ρ) (hB : B ≠ 0) : V ≃ₛₗ[starRingEnd ℂ] V :=
  (equivDualOfInvariantBilinearForm ρ B hB).toLinearEquiv.trans (hermitianEquiv ρ).symm

private theorem hermitianEquiv_conjLinearOfInvariantBilinearForm
    (B : invariantBilinearForms ρ) (hB : B ≠ 0) (x : V) :
    hermitianEquiv ρ (conjLinearOfInvariantBilinearForm ρ B hB x) = B.1 x := by
  exact (hermitianEquiv ρ).apply_symm_apply (B.1 x)

private theorem conjLinearOfInvariantBilinearForm_intertwines
    (B : invariantBilinearForms ρ) (hB : B ≠ 0) (g : G) (x : V) :
    conjLinearOfInvariantBilinearForm ρ B hB (ρ g x) =
      ρ g (conjLinearOfInvariantBilinearForm ρ B hB x) := by
  apply (hermitianEquiv ρ).injective
  rw [hermitianEquiv_intertwines, hermitianEquiv_conjLinearOfInvariantBilinearForm,
    hermitianEquiv_conjLinearOfInvariantBilinearForm]
  exact LinearMap.congr_fun ((equivDualOfInvariantBilinearForm ρ B hB).isIntertwining' g) x

private noncomputable def invariantBilinearFormOfConjLinear (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ g x, J (ρ g x) = ρ g (J x)) : invariantBilinearForms ρ := by
  let B : LinearMap.BilinForm ℂ V := (invariantHermitianForm ρ).comp J.toLinearMap
  refine ⟨B, (mem_invariantBilinearForms ρ B).mpr fun g x y => ?_⟩
  change invariantHermitianForm ρ (J (ρ g x)) (ρ g y) = invariantHermitianForm ρ (J x) y
  rw [hJ, invariantHermitianForm_invariant]

private theorem invariantBilinearFormOfConjLinear_ne_zero (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ g x, J (ρ g x) = ρ g (J x)) : invariantBilinearFormOfConjLinear ρ J hJ ≠ 0 := by
  have := nontrivial_irreducible ρ
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  intro h
  apply hx
  apply J.injective
  apply (hermitianEquiv ρ).injective
  have he := congrArg (fun B : invariantBilinearForms ρ => B.1 x) h
  change hermitianEquiv ρ (J x) = 0 at he
  simpa only [map_zero] using he

/-- A nonzero indicator is equivalent to an invertible conjugate-linear map commuting with the
representation. -/
theorem frobeniusSchurIndicator_ne_zero_iff_conjLinearEquiv :
    frobeniusSchurIndicator (characterClass ρ) ≠ 0 ↔
      ∃ J : V ≃ₛₗ[starRingEnd ℂ] V, ∀ g x, J (ρ g x) = ρ g (J x) := by
  rw [indicator_ne_zero_iff_exists_invariantBilinearForm]
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨conjLinearOfInvariantBilinearForm ρ B hB,
      conjLinearOfInvariantBilinearForm_intertwines ρ B hB⟩
  · rintro ⟨J, hJ⟩
    exact ⟨invariantBilinearFormOfConjLinear ρ J hJ,
      invariantBilinearFormOfConjLinear_ne_zero ρ J hJ⟩

omit [Fintype G] in
private theorem conjLinear_square_eq_smul (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ g x, J (ρ g x) = ρ g (J x)) :
    ∃ c : ℂ, ∀ x, J (J x) = c • x := by
  let f : V →ₗ[ℂ] V := J.toLinearMap.comp J.toLinearMap
  let F : IntertwiningMap ρ ρ := ⟨f, fun g => LinearMap.ext fun x => by
    change J (J (ρ g x)) = ρ g (J (J x))
    rw [hJ, hJ]⟩
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).surjective F
  refine ⟨c, fun x => ?_⟩
  have h := congrArg (fun T : IntertwiningMap ρ ρ => T x) hc.symm
  rw [Algebra.algebraMap_eq_smul_one, IntertwiningMap.smul_apply] at h
  exact h

private theorem hermitian_square_eq_indicator
    (J : V ≃ₛₗ[starRingEnd ℂ] V) (B : invariantBilinearForms ρ)
    (hB : ∀ x, hermitianEquiv ρ (J x) = B.1 x) (x : V) :
    invariantHermitianForm ρ (J x) (J x) =
      frobeniusSchurIndicator (characterClass ρ) * invariantHermitianForm ρ (J (J x)) x := by
  change hermitianEquiv ρ (J x) (J x) =
    frobeniusSchurIndicator (characterClass ρ) * hermitianEquiv ρ (J (J x)) x
  rw [hB, hB]
  exact invariantBilinearForm_swap ρ B (J x) x

private theorem conjLinear_normalize
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hν : frobeniusSchurIndicator (characterClass ρ) = ε) :
    ∃ J : V ≃ₛₗ[starRingEnd ℂ] V, (∀ g x, J (ρ g x) = ρ g (J x)) ∧
      ∀ x, J (J x) = ε • x := by
  have hεNe : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεSq : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεStar : star ε = ε := by rcases hε with h | h <;> rw [h] <;> simp
  have hνNe : frobeniusSchurIndicator (characterClass ρ) ≠ 0 := hν ▸ hεNe
  obtain ⟨B, hB⟩ := (indicator_ne_zero_iff_exists_invariantBilinearForm ρ).mp hνNe
  let J := conjLinearOfInvariantBilinearForm ρ B hB
  have hJ := conjLinearOfInvariantBilinearForm_intertwines ρ B hB
  obtain ⟨c, hc⟩ := conjLinear_square_eq_smul ρ J hJ
  have := nontrivial_irreducible ρ
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let a := (invariantHermitianForm ρ x x).re
  let b := (invariantHermitianForm ρ (J x) (J x)).re
  have ha : 0 < a := invariantHermitianForm_pos ρ hx
  have hb : 0 < b := invariantHermitianForm_pos ρ (x := J x) (fun hn => hx (J.injective (by simpa using hn)))
  have hdiag := hermitian_square_eq_indicator ρ J B
    (hermitianEquiv_conjLinearOfInvariantBilinearForm ρ B hB) x
  rw [hν, hc, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul,
    ← invariantHermitianForm_ofReal_re ρ x, ← invariantHermitianForm_ofReal_re ρ (J x),
    ← mul_assoc] at hdiag
  have hdiag' : (b : ℂ) = (ε * c) * (a : ℂ) := calc
    _ = (a : ℂ) * (c * ε) := by
      simpa only [star_mul, star_ofReal, hεStar, star_star] using congrArg star hdiag
    _ = _ := by ring
  have hs' := congrArg (fun z : ℂ => ε * z) hdiag'
  change ε * (b : ℂ) = ε * ((ε * c) * (a : ℂ)) at hs'
  rw [← mul_assoc ε, ← mul_assoc ε ε, hεSq, one_mul] at hs'
  let r := Real.sqrt (a / b)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos ha hb)
  have hr2 : r * r = a / b := by
    rw [← pow_two]
    exact Real.sq_sqrt (div_nonneg ha.le hb.le)
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hn : (r : ℂ) * (r : ℂ) * c = ε := by
    rw [← Complex.ofReal_mul, hr2, Complex.ofReal_div, div_mul_eq_mul_div,
      mul_comm (a : ℂ) c, div_eq_iff hb']
    exact hs'.symm
  refine ⟨J.trans (LinearEquiv.smulOfNeZero ℂ V (r : ℂ) hr'), ?_, ?_⟩
  · intro g y
    change (r : ℂ) • J (ρ g y) = ρ g ((r : ℂ) • J y)
    rw [hJ, map_smul]
  · intro y
    change (r : ℂ) • J ((r : ℂ) • J y) = ε • y
    rw [map_smulₛₗ, starRingEnd_apply, star_ofReal, hc, smul_smul, smul_smul, hn]

/-- The sign of a nonzero indicator is the square of an appropriately normalized equivariant
conjugate-linear automorphism. -/
theorem frobeniusSchurIndicator_eq_iff_conjLinear_square
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    frobeniusSchurIndicator (characterClass ρ) = ε ↔
      ∃ J : V ≃ₛₗ[starRingEnd ℂ] V, (∀ g x, J (ρ g x) = ρ g (J x)) ∧
        ∀ x, J (J x) = ε • x := by
  refine ⟨conjLinear_normalize ρ ε hε, ?_⟩
  rintro ⟨J, hJ, hsquare⟩
  let B := invariantBilinearFormOfConjLinear ρ J hJ
  have hνNe := (indicator_ne_zero_iff_exists_invariantBilinearForm ρ).mpr
    ⟨B, invariantBilinearFormOfConjLinear_ne_zero ρ J hJ⟩
  have hεStar : star ε = ε := by rcases hε with h | h <;> rw [h] <;> simp
  have := nontrivial_irreducible ρ
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have ha := invariantHermitianForm_pos ρ hx
  have hb := invariantHermitianForm_pos ρ (x := J x) (fun hn => hx (J.injective (by simpa using hn)))
  have hd := hermitian_square_eq_indicator ρ J B (fun _ => rfl) x
  rw [hsquare, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, hεStar, smul_eq_mul,
    ← mul_assoc, ← invariantHermitianForm_ofReal_re ρ x] at hd
  have he := congrArg Complex.re hd
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at he
  have hp : 0 < (frobeniusSchurIndicator (characterClass ρ) * ε).re :=
    pos_of_mul_pos_left (he ▸ hb) ha.le
  rcases frobeniusSchurIndicator_trichotomy ρ with h | h | h
  · exact (hνNe h).elim
  · rcases hε with hε | hε
    · exact h.trans hε.symm
    · norm_num [h, hε] at hp
  · rcases hε with hε | hε
    · norm_num [h, hε] at hp
    · exact h.trans hε.symm

/-- Indicator one is equivalent to an equivariant real structure. -/
theorem frobeniusSchurIndicator_eq_one_iff_realStructure :
    frobeniusSchurIndicator (characterClass ρ) = 1 ↔
      ∃ J : V ≃ₛₗ[starRingEnd ℂ] V, (∀ g x, J (ρ g x) = ρ g (J x)) ∧ Function.Involutive J := by
  simpa only [one_smul, Function.Involutive] using
    frobeniusSchurIndicator_eq_iff_conjLinear_square ρ 1 (Or.inl rfl)

/-- Indicator minus one is equivalent to an equivariant quaternionic structure. -/
theorem frobeniusSchurIndicator_eq_neg_one_iff_quaternionicStructure :
    frobeniusSchurIndicator (characterClass ρ) = -1 ↔
      ∃ J : V ≃ₛₗ[starRingEnd ℂ] V, (∀ g x, J (ρ g x) = ρ g (J x)) ∧
        ∀ x, J (J x) = -x := by
  simpa only [neg_one_smul] using frobeniusSchurIndicator_eq_iff_conjLinear_square ρ (-1) (Or.inr rfl)

end ConjugateLinear

end OpenTanuki.RepresentationTheory
