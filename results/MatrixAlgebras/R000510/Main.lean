import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 4, 5⟩` without its corner term has border rank
at least 20. The second flattening has an identity submatrix of size 20. -/

namespace MatrixAlgebras.R000510

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 4, 5⟩` without its corner term has border rank
at least 20. -/
theorem main (F : Type) [Field F] :
    20 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 3 4 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 3 4 (by norm_num) 0

end MatrixAlgebras.R000510
