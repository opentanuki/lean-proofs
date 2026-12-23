import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 2, 5⟩` with corner coefficient 1 has border
rank at least 10. The second flattening has an identity submatrix of size 10. -/

namespace MatrixAlgebras.R000345

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 2, 5⟩` with corner coefficient 1 has border
rank at least 10. -/
theorem main (F : Type) [Field F] :
    10 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 1 4 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 1 4 (by norm_num) 1

end MatrixAlgebras.R000345
