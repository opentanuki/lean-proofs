import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 3, 5⟩` without its corner term has border rank
at least 15. The second flattening has an identity submatrix of size 15. -/

namespace MatrixAlgebras.R000390

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 3, 5⟩` without its corner term has border rank
at least 15. -/
theorem main (F : Type) [Field F] :
    15 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 2 4 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 2 4 (by norm_num) 0

end MatrixAlgebras.R000390
