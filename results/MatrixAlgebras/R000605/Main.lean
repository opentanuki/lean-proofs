import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨5, 5, 6⟩` with corner coefficient 1 has border
rank at least 30. The second flattening has an identity submatrix of size 30. -/

namespace MatrixAlgebras.R000605

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨5, 5, 6⟩` with corner coefficient 1 has border
rank at least 30. -/
theorem main (F : Type) [Field F] :
    30 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 4 4 5 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 4) 4 5 (by norm_num) 1

end MatrixAlgebras.R000605
