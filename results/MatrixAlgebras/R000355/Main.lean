import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 2, 6⟩` with corner coefficient 1 has border
rank at least 12. The second flattening has an identity submatrix of size 12. -/

namespace MatrixAlgebras.R000355

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 2, 6⟩` with corner coefficient 1 has border
rank at least 12. -/
theorem main (F : Type) [Field F] :
    12 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 1 5 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 1 5 (by norm_num) 1

end MatrixAlgebras.R000355
