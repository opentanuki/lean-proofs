import OpenTanuki.Border.SecantFrame
import OpenTanuki.Standard.MatrixMulTwoCertificate
import OpenTanuki.Standard.Strassen

/-! The border rank of `⟨2, 2, 2⟩` is seven over every field. A six-column frame of
the slice space would pass both degree-three skew tests. Diagonal specialization and
unit-pivot minors rule out every possible coordinate specialization of such a frame. -/

namespace OpenTanuki

universe u

/-- The matrix multiplication tensor of size two has border rank exactly seven. -/
theorem borderRank_matMul_two (F : Type u) [Field F] :
    borderRank (Tensor.matMul (R := F) 2 2 2) = 7 := by
  apply le_antisymm ((borderRank_le_tensorRank _).trans tensorRank_matMul_two_le)
  apply Nat.succ_le_of_lt
  apply lt_borderRank_iff.mpr
  intro h
  obtain ⟨E, hE, φ, A, p, D, hp, hD, ha, hb⟩ := h.exists_skew_frame (by decide)
  let : Field E := hE
  rw [MatrixMulTwoFrame.slices_eq_apply] at hD
  obtain ⟨e, he, he₁, he₂⟩ := MatrixMulTwoFrame.exists_coordinate_frame A p hp D hD
  rcases MatrixMulTwoFrame.coordinate_frame_rank (F := E) e he with h₁ | h₂
  · have hl := h₁.trans he₁
    omega
  · have hl := h₂.trans he₂
    omega

end OpenTanuki
