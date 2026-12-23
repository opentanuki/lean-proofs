import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 3, 3⟩` with corner coefficient 1 has border
rank at least 9. The second flattening has an identity submatrix of size 9. -/

namespace MatrixAlgebras.R000455

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 3, 3⟩` with corner coefficient 1 has border
rank at least 9. -/
theorem main (F : Type) [Field F] :
    9 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 2 2 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 2 2 (by norm_num) 1

end MatrixAlgebras.R000455
