import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 3, 4⟩` with corner coefficient 1 has border
rank at least 12. The second flattening has an identity submatrix of size 12. -/

namespace MatrixAlgebras.R000465

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 3, 4⟩` with corner coefficient 1 has border
rank at least 12. -/
theorem main (F : Type) [Field F] :
    12 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 2 3 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 2 3 (by norm_num) 1

end MatrixAlgebras.R000465
