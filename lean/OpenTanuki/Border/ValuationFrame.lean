import OpenTanuki.Bilinear.TermSpan
import OpenTanuki.Tensor.Flattening
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! A matrix over a field has a nonzero square minor of its rank. For a full-column-rank
matrix over a valued field, a maximal minor normalizes the matrix to an integral frame
whose reduction still has full column rank. -/

namespace OpenTanuki

open Finset Matrix Module

variable {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- An injective matrix with `q` columns has a nonzero maximal minor. -/
theorem exists_det_rows_ne_zero {q : ℕ} (A : Matrix ι (Fin q) F)
    (hA : Function.Injective A.mulVec) :
    ∃ p : Fin q → ι, (A.submatrix p id).det ≠ 0 := by
  classical
  let f : ι → (Fin q → F) →ₗ[F] F := fun i => (LinearMap.proj i).comp A.mulVecLin
  obtain ⟨s, -, hsc, e, he⟩ := exists_eval_basis_in univ f (by
    intro x hx
    apply hA
    rw [Matrix.mulVec_zero]
    exact funext fun i => hx i (mem_univ _))
  have hcard : Fintype.card s = q := by
    rw [Fintype.card_coe, hsc, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let p := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (p i).val, ?_⟩
  apply (isUnit_iff_ne_zero.mp ∘ (Matrix.isUnit_iff_isUnit_det _).mp)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply e.injective
  funext j
  obtain ⟨i, rfl⟩ := p.surjective j
  rw [he, he]
  exact congrFun hxy i

/-- A rank lower bound over a field is witnessed by a nonzero minor. -/
theorem exists_det_submatrix_ne_zero_of_le_rank (A : Matrix ι κ F) {q : ℕ} (h : q ≤ A.rank) :
    ∃ (p : Fin q → ι) (s : Fin q → κ), (A.submatrix p s).det ≠ 0 := by
  classical
  obtain ⟨s, -, hsli, hsp⟩ := termSpan.exists_basis_subset (F := F) A.col univ
  have hsc := termSpan.finrank_eq_card hsli
  rw [hsp] at hsc
  have hr : finrank F (termSpan (F := F) A.col univ) = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact congrArg (fun X : Set (ι → F) => finrank F (Submodule.span F X))
      (show A.col '' (↑(univ : Finset κ) : Set κ) = Set.range A.col by rw [coe_univ, Set.image_univ])
  rw [hr] at hsc
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (hsc ▸ h)
  have htc' : Fintype.card t = q := by rw [Fintype.card_coe, htc]
  let e := (Fintype.equivFinOfCardEq htc').symm
  let c : Fin q → κ := fun i => e i
  have hli : LinearIndependent F (A.col ∘ c) :=
    (show LinearIndependent F (fun i : t => A.col i) from hsli.mono (coe_subset.mpr hts)).comp e e.injective
  obtain ⟨p, hp⟩ := exists_det_rows_ne_zero (A.submatrix id c) (Matrix.mulVec_injective_iff.mpr hli)
  exact ⟨p, c, hp⟩

/-- Specializing coefficients into a field can only lower the rank seen in a field into
which the coefficient ring embeds. -/
theorem matrix_rank_specialize_le {R E L : Type*} [CommRing R] [Field E] [Field L]
    (f : R →+* L) (hf : Function.Injective f) (g : R →+* E) (A : Matrix ι κ R) :
    (A.map g).rank ≤ (A.map f).rank := by
  by_contra! h
  obtain ⟨p, s, hminor⟩ := exists_det_submatrix_ne_zero_of_le_rank (A.map g) (Nat.succ_le_of_lt h)
  have hn : (A.submatrix p s).det ≠ 0 := by
    intro hz
    exact hminor (by rw [submatrix_map, ← RingHom.mapMatrix_apply, ← g.map_det, hz, map_zero])
  have hm : ((A.map f).submatrix p s).det ≠ 0 := by
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← f.map_det, map_ne_zero_iff f hf]
    exact hn
  exact Nat.not_succ_le_self _ (le_rank_of_det_submatrix_ne_zero _ _ _ hm)

theorem matrix_rank_map_field {L : Type*} [Field L] (f : F →+* L) (A : Matrix ι κ F) :
    (A.map f).rank = A.rank := by
  have ha := matrix_rank_specialize_le (RingHom.id F) Function.injective_id f A
  have hb := matrix_rank_specialize_le f f.injective (RingHom.id F) A
  rw [RingHom.coe_id, Matrix.map_id] at ha hb
  exact le_antisymm ha hb

omit [Fintype ι] [Fintype κ] in
/-- Cramer's rule after replacing one row of a square minor. -/
theorem det_submatrix_update_eq {q : ℕ} (A : Matrix ι (Fin q) F) (p : Fin q → ι)
    (i : ι) (j : Fin q) (h : IsUnit (A.submatrix p id).det) :
    (A.submatrix (Function.update p j i) id).det =
      (A.submatrix p id).det * (A * (A.submatrix p id)⁻¹) i j := by
  let P := A.submatrix p id
  have hh := congrFun (P.det_smul_inv_vecMul_eq_cramer_transpose (A i) h) j
  rw [Matrix.cramer_transpose_apply] at hh
  have he : P.updateRow j (A i) = A.submatrix (Function.update p j i) id := by
    ext a c
    by_cases ha : a = j
    · subst a
      simp [P, Matrix.updateRow_apply]
    · simp [P, Matrix.updateRow_apply, ha]
  rw [he] at hh
  exact hh.symm

omit [Fintype κ] in
/-- Selecting a valuation-maximal minor gives an integral matrix that has the identity
at the selected rows and is obtained by a change of basis in the columns. -/
theorem exists_valuation_frame {q : ℕ} (V : ValuationSubring F) (A : Matrix ι (Fin q) F)
    (hA : Function.Injective A.mulVec) :
    ∃ (p : Fin q → ι) (Q : Matrix ι (Fin q) V),
      (A.submatrix p id).det ≠ 0 ∧
      Q.map (SubringClass.subtype V) = A * (A.submatrix p id)⁻¹ ∧ Q.submatrix p id = 1 := by
  classical
  obtain ⟨p₀, hp₀⟩ := exists_det_rows_ne_zero A hA
  let μ (p : Fin q → ι) := V.valuation (A.submatrix p id).det
  obtain ⟨p, -, hp⟩ := univ.exists_max_image μ ⟨p₀, mem_univ _⟩
  let P := A.submatrix p id
  have hpne : P.det ≠ 0 := by
    intro hz
    have hpv := hp p₀ (mem_univ _)
    change V.valuation _ ≤ V.valuation P.det at hpv
    rw [hz, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hpv
    exact hp₀ hpv
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hpne
  let B := A * P⁻¹
  have hB (i : ι) (j : Fin q) : B i j ∈ V := by
    let p' := Function.update p j i
    have hle : V.valuation (A.submatrix p' id).det ≤ V.valuation P.det := hp p' (mem_univ _)
    obtain ⟨b, hb⟩ := (V.valuation_le_iff _ _).mp hle
    have hv : (b : F) * P.det = B i j * P.det := by
      rw [hb, mul_comm (B i j)]
      exact det_submatrix_update_eq A p i j hunit
    exact (mul_right_cancel₀ hpne hv) ▸ b.2
  let Q : Matrix ι (Fin q) V := fun i j => ⟨B i j, hB i j⟩
  refine ⟨p, Q, hpne, rfl, ?_⟩
  have hP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hunit
  ext i j
  have hh := congrFun (congrFun hP i) j
  have hone : (((1 : Matrix (Fin q) (Fin q) V) i j : V) : F) =
      (1 : Matrix (Fin q) (Fin q) F) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hone]
  exact hh

end OpenTanuki
