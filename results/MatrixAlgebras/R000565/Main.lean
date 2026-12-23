import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨4, 4, 6⟩` with corner coefficient 1 has border
rank at least 24. The second flattening has an identity submatrix of size 24. -/

namespace MatrixAlgebras.R000565

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨4, 4, 6⟩` with corner coefficient 1 has border
rank at least 24. -/
theorem main (F : Type) [Field F] :
    24 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 3 3 5 1) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 3) 3 5 (by norm_num) 1

end MatrixAlgebras.R000565
