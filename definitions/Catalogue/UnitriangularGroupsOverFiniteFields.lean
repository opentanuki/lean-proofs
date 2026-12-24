import OpenTanuki.AlgebraicGroups.Triangular

/-! O000713 (Unitriangular groups over finite fields). The group `UT_n(q)` consists of the upper
triangular `n × n` matrices over `𝔽_q` with ones on the diagonal. In Lean it is the group of points
over a field `K` of the framework's unipotent matrix group `MatrixAlgGroup.unipotent K n`, whose
points are the upper unitriangular matrices (`MatrixAlgGroup.mem_points_unipotent`); for the field
`K = 𝔽_q` with `q` elements it is the record's group. -/

namespace Catalogue

open OpenTanuki.AlgebraicGroups

/-- The unitriangular group `UT_n(K)`: the points over the field `K` of the unipotent group of upper
unitriangular `n × n` matrices. -/
abbrev UnitriangularGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type :=
  ↥((MatrixAlgGroup.unipotent K n).points K)

end Catalogue
