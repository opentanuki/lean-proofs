import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 2, 4⟩` without its corner term has border rank
at least 8. The second flattening has an identity submatrix of size 8. -/

namespace MatrixAlgebras.R000340

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 2, 4⟩` without its corner term has border rank
at least 8. -/
theorem main (F : Type) [Field F] :
    8 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 1 3 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 1 3 (by norm_num) 0

end MatrixAlgebras.R000340
