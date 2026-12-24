import Catalogue.AffineGroupsOfTheLine
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! O000716 (Frobenius groups of order pd). For a prime `p` and a divisor `d` of `p - 1`, the group
`C_p ⋊ C_d` is the subgroup of the affine group `AGL_1(p)` of the maps `x ↦ αx + β` with `α^d = 1`.
In Lean it is the subgroup of the matrices `[[α, β], [0, 1]]` over `ZMod p` whose leading entry lies
in the group `rootsOfUnity d (ZMod p)` of the units with `α^d = 1`, embedded in `GL_1` as scalar
matrices. -/

namespace Catalogue

open OpenTanuki.AlgebraicGroups

/-- The units `α` of `ZMod p` with `α^d = 1`, as scalar `1 × 1` matrices. -/
def FrobeniusGroupsOfOrderPd.rootsMatrices (p d : ℕ) : Subgroup (GL (Fin 1) (ZMod p)) :=
  (rootsOfUnity d (ZMod p)).map (Units.map (Matrix.scalar (Fin 1) : ZMod p →+* _).toMonoidHom)

/-- The group `C_p ⋊ C_d`: the matrices `[[α, β], [0, 1]]` over `ZMod p` with `α^d = 1`, the affine
maps `x ↦ αx + β` with `α` in the subgroup of order `d` of `𝔽_p^×`. -/
abbrev FrobeniusGroupsOfOrderPd (p d : ℕ) : Type :=
  ↥(MatrixAlgGroup.affineSubgroup (FrobeniusGroupsOfOrderPd.rootsMatrices p d))

end Catalogue
