import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 4, 6⟩` without its corner term has border rank
at least 24. The second flattening has an identity submatrix of size 24. -/

namespace MatrixAlgebras.R000520

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 4, 6⟩` without its corner term has border rank
at least 24. -/
theorem main (F : Type) [Field F] :
    24 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 3 5 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 3 5 (by norm_num) 0

end MatrixAlgebras.R000520
