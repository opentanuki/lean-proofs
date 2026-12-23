import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 4, 6⟩` without its corner term has border rank
at least 24. The second flattening has an identity submatrix of size 24. -/

namespace MatrixAlgebras.R000430

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 4, 6⟩` without its corner term has border rank
at least 24. -/
theorem main (F : Type) [Field F] :
    24 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 3 5 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 3 5 (by norm_num) 0

end MatrixAlgebras.R000430
