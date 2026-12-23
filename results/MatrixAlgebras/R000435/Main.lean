import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 5, 5⟩` with corner coefficient 1 has border
rank at least 25. The second flattening has an identity submatrix of size 25. -/

namespace MatrixAlgebras.R000435

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 5, 5⟩` with corner coefficient 1 has border
rank at least 25. -/
theorem main (F : Type) [Field F] :
    25 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 4 4 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 4 4 (by norm_num) 1

end MatrixAlgebras.R000435
