import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨3, 3, 3⟩` without its corner term has border rank
at least 9. The second flattening has an identity submatrix of size 9. -/

namespace MatrixAlgebras.R000460

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 3, 3⟩` without its corner term has border rank
at least 9. -/
theorem main (F : Type) [Field F] :
    9 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 2 2 2 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 2) 2 2 (by norm_num) 0

end MatrixAlgebras.R000460
