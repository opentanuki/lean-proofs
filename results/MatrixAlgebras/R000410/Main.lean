import OpenTanuki.Catalogue.OneLayerBoundaryKoszul

/-! Over every field, the one-layer boundary of `⟨2, 4, 4⟩` without its corner term has border rank
at least 16. The second flattening has an identity submatrix of size 16. -/

namespace MatrixAlgebras.R000410

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 4, 4⟩` without its corner term has border rank
at least 16. -/
theorem main (F : Type) [Field F] :
    16 ≤ borderRank (Tensor.oneLayerBoundaryKoszul (R := F) 1 3 3 0) := by
  simpa using Tensor.le_borderRank_oneLayerBoundary (F := F) (a := 1) 3 3 (by norm_num) 0

end MatrixAlgebras.R000410
