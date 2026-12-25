import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare

/-! Tensor rank bounds for the two-step nilpotent algebras `N(B)` with one-dimensional square.

The algebra `N(B)` has the basis `v_1, …, v_{d-1}, z`, with `v_i v_j := B(v_i, v_j) z` and every
product with `z` equal to zero. Every product is therefore a multiple of `z`, and the basis vector
`z` contributes nothing as a left factor. A tensor whose entries vanish outside one index `z` of
the third mode and outside a set `s` of indices of the first mode is a sum of `|s|` decomposable
tensors, one for each first-mode slice, so multiplication and the commutator of `N(B)` have
tensor rank at most `d - 1`. In the other direction, the first flattening of the structure
tensor contains the Gram matrix `B` as the submatrix on the rows `v_i` and the columns `(v_j, z)`,
and the first flattening of the commutator tensor contains `B - Bᵀ`, so an invertible Gram matrix
gives the lower bound `d - 1`. -/

namespace OpenTanuki.Phase1.TwoStepNilpotentAlgebras

open Catalogue Module

/-- Let `T` be a tensor of format `m × n × k` whose entries vanish unless the first index lies in
a set `s` and the third index is `z`. Then the tensor rank of `T` is at most the size of `s`: the
tensor is the sum over `a ∈ s` of the decomposable tensors `e_a ⊗ T(a, ·, z) ⊗ e_z`. -/
theorem tensorRank_le_card_of_slices {R : Type*} [CommRing R] {m n k : ℕ} (T : Tensor m n k R)
    (s : Finset (Fin m)) (z : Fin k) (h : ∀ a b c, T a b c ≠ 0 → a ∈ s ∧ c = z) :
    tensorRank T ≤ s.card := by
  classical
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum s (fun i => Pi.single i 1) (fun i j => T i j z)
    (fun _ => Pi.single z 1) ?_
  funext a b c
  simp only [Tensor.pure, Finset.sum_apply]
  by_cases hac : a ∈ s ∧ c = z
  · obtain ⟨ha, rfl⟩ := hac
    rw [Finset.sum_eq_single_of_mem a ha fun i _ hia => by simp [Ne.symm hia]]
    simp
  · have h0 : T a b c = 0 := by
      by_contra hne
      exact hac (h a b c hne)
    rw [h0]
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    by_cases hia : a = i
    · subst hia
      have hc : c ≠ z := fun hc => hac ⟨hi, hc⟩
      simp [hc]
    · simp [Pi.single_apply, hia]

variable {d : ℕ} {F : Type*} [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F)

/-- The structure constants of `N(B)` vanish unless the first index is one of the `v_i`, that
is, not the last index, and the third index is the last one, `z`. -/
theorem tensor_ne_zero (hd : 0 < d) {a b c : Fin d}
    (h : TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor d B a b c ≠ 0) :
    (a : ℕ) < d - 1 ∧ (b : ℕ) < d - 1 ∧ c = ⟨d - 1, by omega⟩ := by
  simp only [TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor] at h
  split_ifs at h with hh
  · exact ⟨hh.1, hh.2.1, Fin.ext hh.2.2⟩
  · exact absurd rfl h

/-- The last index `z` does not lie among the first-mode indices `v_i`. -/
theorem mem_erase_last (hd : 0 < d) {a : Fin d} (ha : (a : ℕ) < d - 1) :
    a ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d) :=
  Finset.mem_erase.mpr ⟨fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega, Finset.mem_univ _⟩

/-- The set of indices other than the last one has `d - 1` elements. -/
theorem card_erase_last (hd : 0 < d) :
    (Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d)).card = d - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Multiplication in `N(B)`, for `d ≥ 1`, has tensor rank at most `d - 1`. -/
theorem algebraRank_le (hd : 0 < d) :
    algebraRank F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) ≤ d - 1 := by
  rw [algebraRank_structAlg, ← card_erase_last hd]
  exact tensorRank_le_card_of_slices _ _ _ fun a b c h =>
    ⟨mem_erase_last hd (tensor_ne_zero B hd h).1, (tensor_ne_zero B hd h).2.2⟩

/-- The commutator of `N(B)`, for `d ≥ 1`, has tensor rank at most `d - 1`. -/
theorem commutator_le (hd : 0 < d) :
    bilinearRank (LinearMap.mul F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) -
      (LinearMap.mul F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B)).flip) ≤ d - 1 := by
  rw [bilinearRank_structAlg_commutator, ← card_erase_last hd]
  refine tensorRank_le_card_of_slices _ _ ⟨d - 1, by omega⟩ fun a b c h => ?_
  by_cases h₁ : TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor d B a b c = 0
  · have h₂ : TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor d B b a c ≠ 0 := by
      intro h₂
      exact h (by simp only [h₁, h₂, sub_zero])
    exact ⟨mem_erase_last hd (tensor_ne_zero B hd h₂).2.1, (tensor_ne_zero B hd h₂).2.2⟩
  · exact ⟨mem_erase_last hd (tensor_ne_zero B hd h₁).1, (tensor_ne_zero B hd h₁).2.2⟩

/-- The rows `v_i` of the flattenings, as indices of `N(B)`. -/
def rowIndex (hd : 0 < d) (i : Fin (d - 1)) : Fin d := ⟨i, by have := i.2; omega⟩

/-- The columns `(v_j, z)` of the first flattenings. -/
def colIndex (hd : 0 < d) (j : Fin (d - 1)) : Fin d × Fin d :=
  (⟨j, by have := j.2; omega⟩, ⟨d - 1, by omega⟩)

/-- If the Gram matrix `B` is invertible, multiplication in `N(B)` has tensor rank at least
`d - 1`: the first flattening of the structure tensor contains `B` as a submatrix. -/
theorem le_algebraRank (hd : 0 < d) (hB : B.det ≠ 0) :
    d - 1 ≤ algebraRank F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) := by
  rw [algebraRank_structAlg]
  refine le_trans ?_ (rank_flatFirst_le _)
  refine le_rank_of_det_submatrix_ne_zero _ (rowIndex hd) (colIndex hd) ?_
  convert hB using 2
  ext i j
  simp [Tensor.flatFirst, rowIndex, colIndex, TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor]

/-- If `B - Bᵀ` is invertible, the commutator of `N(B)` has tensor rank at least `d - 1`: the first
flattening of the commutator tensor contains `B - Bᵀ` as a submatrix. -/
theorem le_commutator (hd : 0 < d) (hB : (B - B.transpose).det ≠ 0) :
    d - 1 ≤ bilinearRank (LinearMap.mul F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) -
      (LinearMap.mul F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B)).flip) := by
  rw [bilinearRank_structAlg_commutator]
  refine le_trans ?_ (rank_flatFirst_le _)
  refine le_rank_of_det_submatrix_ne_zero _ (rowIndex hd) (colIndex hd) ?_
  convert hB using 2
  ext i j
  simp [Tensor.flatFirst, rowIndex, colIndex, TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor]

end OpenTanuki.Phase1.TwoStepNilpotentAlgebras
