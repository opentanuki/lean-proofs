import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 5, 5⟩` without its corner term has border rank
at least 25. The second flattening has an identity submatrix of size 25. -/

namespace MatrixAlgebras.R000530

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 5, 5⟩` without its corner term has border rank
at least 25. -/
theorem main (F : Type) [Field F] :
    25 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 4 4 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 4 4 (by norm_num) 0

end MatrixAlgebras.R000530
