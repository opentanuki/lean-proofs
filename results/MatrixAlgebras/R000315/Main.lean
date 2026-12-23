import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 2, 2⟩` with corner coefficient 1 has border
rank at least 4. The second flattening has an identity submatrix of size 4. -/

namespace MatrixAlgebras.R000315

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 2, 2⟩` with corner coefficient 1 has border
rank at least 4. -/
theorem main (F : Type) [Field F] :
    4 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 1 1 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 1 1 (by norm_num) 1

end MatrixAlgebras.R000315
