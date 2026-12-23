import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨4, 4, 5⟩` with corner coefficient 1 has border
rank at least 20. The second flattening has an identity submatrix of size 20. -/

namespace MatrixAlgebras.R000555

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨4, 4, 5⟩` with corner coefficient 1 has border
rank at least 20. -/
theorem main (F : Type) [Field F] :
    20 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 3 3 4 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 3) 3 4 (by norm_num) 1

end MatrixAlgebras.R000555
