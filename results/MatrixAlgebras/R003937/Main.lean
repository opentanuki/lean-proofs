import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over every field of characteristic `2`, the tensor rank of `16 × 16` matrix multiplication is at most `2209`. -/

namespace MatrixAlgebras.R003937

open OpenTanuki

/-- Over every field of characteristic `2`, the tensor rank of `16 × 16` matrix multiplication is at most `2209`. -/
theorem main (F : Type*) [Field F] [CharP F 2] :
    tensorRank (Tensor.matMul (R := F) 16 16 16) ≤ 2209 := by
  have h : tensorRank (Tensor.matMul (R := F) 4 4 4) ≤ 47 := by
    simpa only [Tensor.matMul_map] using
      tensorRank_le (FlipGraphSchemes.zmodFourFourFour.map (ZMod.castHom (dvd_refl 2) F))
  exact le_trans (tensorRank_matMul_mul_le (R := F) 4 4 4 4 4 4)
    (le_trans (Nat.mul_le_mul h h) (by norm_num))

end MatrixAlgebras.R003937
