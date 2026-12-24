import OpenTanuki.AlgebraicGroups.Affine

/-! O000738 (Affine general linear groups over finite fields). The group `AGL_n(q)` of the affine
maps `x ↦ Ax + b` of `𝔽_q^n` is isomorphic to the group of the `(n + 1) × (n + 1)` matrices
`[[A, b], [0, 1]]` with `A` invertible. In Lean it is the group of points over a field `K` of the
framework's affine extension `(MatrixAlgGroup.generalLinear K n).affine`, whose points are these
matrices (`MatrixAlgGroup.points_affine`), with the homogeneous coordinate last; for the field
`K = 𝔽_q` with `q` elements it is the record's group. -/

namespace Catalogue

open OpenTanuki.AlgebraicGroups

/-- The affine general linear group `AGL_n(K)`: the matrices `[[A, b], [0, 1]]` of degree `n + 1`
over the field `K` with `A` invertible. -/
abbrev AffineGeneralLinearGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type :=
  ↥((MatrixAlgGroup.generalLinear K n).affine.points K)

end Catalogue
