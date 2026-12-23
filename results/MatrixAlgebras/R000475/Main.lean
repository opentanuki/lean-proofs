import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 3, 5⟩` with corner coefficient 1 has border
rank at least 15. The second flattening has an identity submatrix of size 15. -/

namespace MatrixAlgebras.R000475

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 3, 5⟩` with corner coefficient 1 has border
rank at least 15. -/
theorem main (F : Type) [Field F] :
    15 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 2 4 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 2 4 (by norm_num) 1

end MatrixAlgebras.R000475
