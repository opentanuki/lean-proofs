import OpenTanuki.Border.WeightedFrame
import OpenTanuki.Standard.MatrixMultiplication

/-! The slice space of `⟨2, 2, 2⟩` has a twelve-dimensional coordinate complement.
The two factors admit diagonal weights under which these twelve coordinates have
distinct weights and the slice columns are homogeneous. -/

namespace OpenTanuki.MatrixMulTwoFrame

open Finset Matrix Module

abbrev Rows := Fin 4 × Fin 4
abbrev Columns := Fin 4 ⊕ Fin 2

private def splitFour (i : Fin 4) : Fin 2 × Fin 2 := finProdFinEquiv.symm i

private def splitTwelve : Fin 12 ≃ Fin 2 × (Fin 3 × Fin 2) :=
  (finProdFinEquiv (m := 2) (n := 6)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 3) (n := 2)).symm)

/-- In each outer coordinate, the complement uses the two off-diagonal entries and
one diagonal entry of the inner `2 × 2` block. -/
def complementRow (i : Fin 12) : Rows :=
  let (a, t, c) := splitTwelve i
  (finProdFinEquiv (a, if t = 2 then (1 : Fin 2) else 0),
    finProdFinEquiv (if t = 0 then (1 : Fin 2) else 0, c))

private def sliceRow (o : Fin 4) : Rows :=
  let (a, c) := splitFour o
  (finProdFinEquiv (a, (1 : Fin 2)), finProdFinEquiv ((1 : Fin 2), c))

/-- The four third-mode slices, as bipartite columns over the integers. -/
def slices : Matrix Rows (Fin 4) ℤ := fun i o => Tensor.matMul 2 2 2 i.1 i.2 o

/-- The twelve coordinate columns complementary to the slice space. -/
def complement : Matrix Rows (Fin 12) ℤ := fun i o => if i = complementRow o then 1 else 0

private def sliceProjection : Matrix (Fin 4) Rows ℤ :=
  fun o i => if i = sliceRow o then 1 else 0

private def complementProjection : Matrix (Fin 12) Rows ℤ := fun o i =>
  let (a, t, c) := splitTwelve o
  (if i = complementRow o then 1 else 0) -
    (if t = 1 ∧ i = sliceRow (finProdFinEquiv (a, c)) then 1 else 0)

private def firstWeight (i : Fin 4) : ℕ := 6 * (splitFour i).1.val + 2 * (splitFour i).2.val

private def secondWeight (i : Fin 4) : ℕ := 2 * (1 - (splitFour i).1.val) + (splitFour i).2.val

private def sliceWeight (i : Fin 4) : ℕ := 6 * (splitFour i).1.val + 2 + (splitFour i).2.val

private theorem projectors_int : slices * sliceProjection + complement * complementProjection = 1 := by
  have h : ∀ p : Rows × Rows, (slices * sliceProjection + complement * complementProjection) p.1 p.2 =
      (1 : Matrix Rows Rows ℤ) p.1 p.2 := by decide +kernel
  exact Matrix.ext fun i j => h (i, j)

private theorem weights_int :
    (∀ i j, slices i j = 0 ∨ sliceWeight j = firstWeight i.1 + secondWeight i.2) ∧
      (∀ i j, complement i j = 0 ∨ j.val = firstWeight i.1 + secondWeight i.2) := by
  constructor
  · have h : ∀ p : Rows × Fin 4, slices p.1 p.2 = 0 ∨
        sliceWeight p.2 = firstWeight p.1.1 + secondWeight p.1.2 := by decide +kernel
    exact fun i j => h (i, j)
  · have h : ∀ p : Rows × Fin 12, complement p.1 p.2 = 0 ∨
        p.2.val = firstWeight p.1.1 + secondWeight p.1.2 := by decide +kernel
    exact fun i j => h (i, j)

theorem slices_eq_apply {F E : Type*} [Field F] [Field E] (φ : F →+* E) :
    (fun i o => φ ((Tensor.matMul 2 2 2 : Tensor 4 4 4 F) i.1 i.2 o) : Matrix Rows (Fin 4) E) =
      slices.map (Int.castRingHom E) := by
  apply Matrix.ext
  intro i o
  change φ ((Tensor.matMul 2 2 2 : Tensor 4 4 4 F) i.1 i.2 o) = (slices i o : E)
  simp [slices, Tensor.matMul, apply_ite φ]

private theorem rank_add_le {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ F) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_sup.mpr ⟨A.col j, Submodule.subset_span (Set.mem_range_self j),
    B.col j, Submodule.subset_span (Set.mem_range_self j), rfl⟩

/-- Any six-column frame containing the slice space and satisfying upper bounds on both
skew ranks yields two distinct coordinate columns satisfying the same bounds. -/
theorem exists_coordinate_frame {F : Type*} [Field F] (A : Matrix Rows (Fin 6) F)
    (p : Fin 6 → Rows) (hp : A.submatrix p id = 1) (J : Matrix (Fin 6) (Fin 4) F)
    (hJ : slices.map (Int.castRingHom F) = A * J) :
    ∃ e : Fin 2 → Fin 12, Function.Injective e ∧
      (skewFrame (Matrix.fromCols (slices.map (Int.castRingHom F))
        ((complement.map (Int.castRingHom F)).submatrix id e))).rank ≤ (skewFrame A).rank ∧
      (skewFrame (swapFrame (Matrix.fromCols (slices.map (Int.castRingHom F))
        ((complement.map (Int.castRingHom F)).submatrix id e)))).rank ≤ (skewFrame (swapFrame A)).rank := by
  classical
  let f := Int.castRingHom F
  let W := slices.map f
  let U := complement.map f
  let P := sliceProjection.map f
  let Q := complementProjection.map f
  have hsplit : W * P + U * Q = 1 := by
    have h := congrArg (fun M : Matrix Rows Rows ℤ => M.map f) projectors_int
    simpa only [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] using h
  have hdecomp {s : Type} (B : Matrix Rows s F) : B = W * (P * B) + U * (Q * B) := by
    rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc U, ← Matrix.add_mul, hsplit, Matrix.one_mul]
  have hrank : 6 ≤ A.rank := by
    have h := Matrix.rank_submatrix_le A p id
    rw [hp, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  let T := Q * A
  have hT : 2 ≤ T.rank := by
    have hr : A.rank ≤ 4 + T.rank := by
      conv_lhs => rw [hdecomp A]
      refine (rank_add_le _ _).trans (Nat.add_le_add ?_ (Matrix.rank_mul_le_right U T))
      exact (Matrix.rank_mul_le_left _ _).trans (by
        simpa only [Fintype.card_fin] using W.rank_le_card_width)
    omega
  obtain ⟨drows, dcols, hminor⟩ := exists_det_submatrix_ne_zero_of_le_rank T hT
  let A' := A.submatrix id dcols
  let D := T.submatrix id dcols
  have hD : Function.Injective D.mulVec := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_det_ne_zero hminor
    exact funext fun i => congrFun hxy (drows i)
  have hQD : Q * A' = D := rfl
  let E : Matrix (Fin 6) (Fin 2) F := fun i j => if i = dcols j then 1 else 0
  have hE : A * E = A' := by
    apply Matrix.ext
    intro i j
    change (∑ k, A i k * (if k = dcols j then 1 else 0)) = A i (dcols j)
    simp [mul_ite]
  let K := E - J * (P * A')
  have hK : A * K = U * D := by
    rw [Matrix.mul_sub, hE, ← Matrix.mul_assoc, ← hJ]
    rw [sub_eq_iff_eq_add, add_comm]
    have hh := hdecomp A'
    rwa [hQD] at hh
  have hf : Matrix.fromCols W (U * D) = A * Matrix.fromCols J K := by
    rw [Matrix.mul_fromCols, hK, ← hJ]
  have h₁ : (skewFrame (Matrix.fromCols W (U * D))).rank ≤ (skewFrame A).rank := by
    rw [hf]
    exact rank_skewFrame_mul_le _ _
  have h₂ : (skewFrame (swapFrame (Matrix.fromCols W (U * D)))).rank ≤ (skewFrame (swapFrame A)).rank := by
    rw [hf, swapFrame_mul]
    exact rank_skewFrame_mul_le _ _
  have hW : ∀ i j, W i j ≠ 0 → sliceWeight j = firstWeight i.1 + secondWeight i.2 := by
    intro i j h
    exact (weights_int.1 i j).resolve_left fun hz => h (by change f (slices i j) = 0; rw [hz, map_zero])
  have hU : ∀ i j, U i j ≠ 0 → j.val = firstWeight i.1 + secondWeight i.2 := by
    intro i j h
    exact (weights_int.2 i j).resolve_left fun hz => h (by change f (complement i j) = 0; rw [hz, map_zero])
  obtain ⟨e, he, he₁, he₂⟩ := exists_weighted_skew_restriction W U D hD firstWeight secondWeight sliceWeight hW hU
  exact ⟨e, he, he₁.trans h₁, he₂.trans h₂⟩

end OpenTanuki.MatrixMulTwoFrame
