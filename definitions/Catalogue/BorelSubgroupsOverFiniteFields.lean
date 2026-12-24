import OpenTanuki.AlgebraicGroups.Triangular

/-! O000731 (Borel subgroups over finite fields). The Borel subgroup `B_n(q)` consists of the
invertible upper triangular `n × n` matrices over `𝔽_q`. In Lean it is the group of points over a
field `K` of the framework's Borel matrix group `MatrixAlgGroup.borel K n`, whose points are the
invertible upper triangular matrices (`MatrixAlgGroup.mem_points_borel`); for the field `K = 𝔽_q`
with `q` elements it is the record's group. -/

namespace Catalogue

open OpenTanuki.AlgebraicGroups

/-- The Borel subgroup `B_n(K)`: the points over the field `K` of the group of invertible upper
triangular `n × n` matrices. -/
abbrev BorelSubgroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type :=
  ↥((MatrixAlgGroup.borel K n).points K)

end Catalogue
