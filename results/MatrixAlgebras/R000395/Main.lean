import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 3, 6⟩` with corner coefficient 1 has border
rank at least 18. The second flattening has an identity submatrix of size 18. -/

namespace MatrixAlgebras.R000395

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 3, 6⟩` with corner coefficient 1 has border
rank at least 18. -/
theorem main (F : Type) [Field F] :
    18 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 2 5 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 2 5 (by norm_num) 1

end MatrixAlgebras.R000395
