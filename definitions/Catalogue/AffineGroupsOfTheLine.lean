import Catalogue.AffineGeneralLinearGroupsOverFiniteFields

/-! O000715 (Affine groups of the line). The group `AGL_1(q)` of the maps `x ↦ αx + β` of `𝔽_q`
with `α ≠ 0` is the affine general linear group of record O000738 for `n = 1`, the matrices
`[[α, β], [0, 1]]` over a field `K`; for the field `K = 𝔽_q` with `q` elements it is the record's
group. -/

namespace Catalogue

/-- The affine group `AGL_1(K)` of the line: the matrices `[[α, β], [0, 1]]` over the field `K` with
`α ≠ 0`. -/
abbrev AffineGroupsOfTheLine (K : Type) [Field K] : Type := AffineGeneralLinearGroupsOverFiniteFields 1 K

end Catalogue
