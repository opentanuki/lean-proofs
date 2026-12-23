import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 4, 4⟩` with corner coefficient 1 has border
rank at least 16. The second flattening has an identity submatrix of size 16. -/

namespace MatrixAlgebras.R000495

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 4, 4⟩` with corner coefficient 1 has border
rank at least 16. -/
theorem main (F : Type) [Field F] :
    16 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 3 3 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 3 3 (by norm_num) 1

end MatrixAlgebras.R000495
