import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 2, 3⟩` with corner coefficient 1 has border
rank at least 6. The second flattening has an identity submatrix of size 6. -/

namespace MatrixAlgebras.R000325

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 2, 3⟩` with corner coefficient 1 has border
rank at least 6. -/
theorem main (F : Type) [Field F] :
    6 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 1 2 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 1 2 (by norm_num) 1

end MatrixAlgebras.R000325
