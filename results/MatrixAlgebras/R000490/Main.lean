import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 3, 6⟩` without its corner term has border rank
at least 18. The second flattening has an identity submatrix of size 18. -/

namespace MatrixAlgebras.R000490

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 3, 6⟩` without its corner term has border rank
at least 18. -/
theorem main (F : Type) [Field F] :
    18 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 2 5 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 2 5 (by norm_num) 0

end MatrixAlgebras.R000490
