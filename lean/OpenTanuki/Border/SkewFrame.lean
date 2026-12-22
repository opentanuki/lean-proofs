import OpenTanuki.Border.ValuationFrame

/-! Skew-symmetrizing a frame of bipartite vectors in either factor produces the two
degree-three maps of the border apolarity test. The resulting ranks are invariant under
changes of frame and under invertible rescalings in the two factors. -/

namespace OpenTanuki

open Finset Matrix Module

/-- The ordered pairs indexing an alternating square. -/
abbrev SkewPair (ι : Type*) [LT ι] := {p : ι × ι // p.1 < p.2}

variable {R : Type*} [CommRing R] {F : Type*} [Field F] {ι κ s t : Type*}
  [LinearOrder ι]

/-- Skew-symmetrization between the first factor of a bipartite vector and a new copy
of that factor. The columns are indexed by a vector of the frame and a new coordinate. -/
def skewFrame (A : Matrix (ι × κ) s R) : Matrix (SkewPair ι × κ) (s × ι) R :=
  fun i j => (if j.2 = i.1.val.1 then A (i.1.val.2, i.2) j.1 else 0) -
    (if j.2 = i.1.val.2 then A (i.1.val.1, i.2) j.1 else 0)

/-- The bipartite frame with its two factors exchanged. -/
def swapFrame (A : Matrix (ι × κ) s R) : Matrix (κ × ι) s R := A.submatrix Prod.swap id

theorem skewFrame_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (ι × κ) s R) :
    skewFrame (A.map f) = (skewFrame A).map f := by
  ext i j
  simp [skewFrame, map_sub, apply_ite f]

omit [LinearOrder ι] in
theorem swapFrame_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (ι × κ) s R) :
    swapFrame (A.map f) = (swapFrame A).map f := rfl

variable [Fintype ι] [Fintype κ] [Fintype s] [Fintype t]

omit [Fintype κ] [Fintype t] in
theorem skewFrame_mul (A : Matrix (ι × κ) s R) (B : Matrix s t R) :
    skewFrame (A * B) = skewFrame A *
      Matrix.of (fun (i : s × ι) (j : t × ι) => if i.2 = j.2 then B i.1 j.1 else 0) := by
  classical
  apply Matrix.ext
  intro i j
  simp only [skewFrame, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, sum_ite_eq']
  by_cases h₁ : j.2 = i.1.val.1 <;> by_cases h₂ : j.2 = i.1.val.2 <;>
    simp [h₁, h₂, sub_mul, Finset.sum_sub_distrib]

omit [LinearOrder ι] [Fintype ι] [Fintype κ] [Fintype t] in
theorem swapFrame_mul (A : Matrix (ι × κ) s R) (B : Matrix s t R) :
    swapFrame (A * B) = swapFrame A * B := rfl

omit [Fintype κ] in
theorem rank_skewFrame_mul_le (A : Matrix (ι × κ) s F) (B : Matrix s t F) :
    (skewFrame (A * B)).rank ≤ (skewFrame A).rank := by
  rw [skewFrame_mul]
  exact Matrix.rank_mul_le_left _ _

/-- Rescale the rows of a bipartite frame by a product of two coordinate scalars. -/
def scaleFrame (a : ι → R) (b : κ → R) (A : Matrix (ι × κ) s R) : Matrix (ι × κ) s R :=
  fun i j => a i.1 * b i.2 * A i j

omit [LinearOrder ι] [Fintype ι] [Fintype κ] [Fintype s] in
theorem swapFrame_scaleFrame (a : ι → R) (b : κ → R) (A : Matrix (ι × κ) s R) :
    swapFrame (scaleFrame a b A) = scaleFrame b a (swapFrame A) := by
  ext i j
  change a i.2 * b i.1 * A (i.2, i.1) j = b i.1 * a i.2 * A (i.2, i.1) j
  rw [mul_comm (a i.2)]

theorem rank_skewFrame_scale_le (a : ι → F) (b : κ → F) (A : Matrix (ι × κ) s F)
    (ha : ∀ i, a i ≠ 0) :
    (skewFrame (scaleFrame a b A)).rank ≤ (skewFrame A).rank := by
  classical
  have h : skewFrame (scaleFrame a b A) =
      diagonal (fun i : SkewPair ι × κ => a i.1.val.1 * a i.1.val.2 * b i.2) * skewFrame A *
        diagonal (fun j : s × ι => (a j.2)⁻¹) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hne := ne_of_lt i.1.prop
    by_cases h₁ : j.2 = i.1.val.1
    · simp [skewFrame, scaleFrame, h₁, hne]
      field_simp [ha]
    · by_cases h₂ : j.2 = i.1.val.2
      · simp [skewFrame, scaleFrame, h₂, hne.symm]
        field_simp [ha]
      · simp [skewFrame, h₁, h₂]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The columns of a frame made of nonzero rank-one vectors give independent vectors
in the kernel of its skew-symmetrization. -/
theorem rank_skewFrame_product_add_le (a : s → ι → F) (b : s → κ → F)
    (ha : ∀ j, ∃ i, a j i ≠ 0) :
    (skewFrame (fun i j => a j i.1 * b j i.2)).rank + Fintype.card s ≤ Fintype.card (s × ι) := by
  classical
  let A : Matrix (ι × κ) s F := fun i j => a j i.1 * b j i.2
  let K : Matrix (s × ι) s F := fun i j => if i.1 = j then a j i.2 else 0
  have hzero : skewFrame A * K = 0 := by
    apply Matrix.ext
    intro i j
    change (∑ u : s × ι, skewFrame A i u * K u j) = 0
    rw [Fintype.sum_prod_type_right]
    simp [K, mul_ite, skewFrame, A, sub_mul, ite_mul, sum_sub_distrib]
    ring
  have hi : Function.Injective K.mulVec := by
    intro x y he
    funext j
    obtain ⟨i, hi⟩ := ha j
    have he' := congrFun he (j, i)
    simp only [Matrix.mulVec, dotProduct, K, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at he'
    exact mul_left_cancel₀ hi he'
  have hrank : K.rank = Fintype.card s := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hi, Module.finrank_fintype_fun_eq_card]
  exact hrank ▸ Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero

end OpenTanuki
