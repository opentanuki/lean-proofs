import Catalogue.AffineGroups
import Mathlib.LinearAlgebra.CrossProduct

/-! The rigid motion group and its maps: O000870 (Rigid motion group SE(3)), M002845 (Rigid motion
composition), and M002846 (Rigid motion adjoint action).

The rigid motion group `SE(3)` over a commutative ring `R` is the special Euclidean group of
three-dimensional space, the affine extension of `SO(3)`. A point is stored by the nine entries of
its rotation `A` in row-major order followed by its translation `t`. Its adjoint action on twists
`(ω, v)` in the basis `J_1, J_2, J_3, P_1, P_2, P_3` of `se(3)_R` is `(Aω, Av + t × Aω)`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The rigid motion group `SE(3)` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the matrices `[[A, t], [0, 1]]` with `A` in `SO(3)` over `S` and `t ∈ S³`. -/
noncomputable abbrev RigidMotionGroup (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R (3 + 1) :=
  (MatrixAlgGroup.specialFormIsometry.{u, v} (1 : Matrix (Fin 3) (Fin 3) R)).affine

/-- The composition of rigid motions, `(A, t)(A', t') := (AA', At' + t)`, on the twelve coordinates
of the first motion followed by those of the second. -/
noncomputable def rigidMotionComposition (R : Type*) [CommRing R] :
    Fin (3 * 3 + 3) → MvPolynomial (Fin ((3 * 3 + 3) + (3 * 3 + 3))) R :=
  affineGroupMultiplication 3 R

/-- The adjoint action of `SE(3)` on `se(3)_R`, `((A, t), (ω, v)) ↦ (Aω, Av + t × Aω)`, on the twelve
coordinates of the motion followed by the coordinates `ω_1, ω_2, ω_3, v_1, v_2, v_3` of the twist. -/
noncomputable def rigidMotionAdjointAction (R : Type*) [CommRing R] :
    Fin (3 + 3) → MvPolynomial (Fin ((3 * 3 + 3) + (3 + 3))) R :=
  let A := LieGroups.affineLinear R (Fin.castAdd (3 + 3))
  let t := LieGroups.affineTranslation R (Fin.castAdd (3 + 3))
  let ω : Fin 3 → MvPolynomial (Fin ((3 * 3 + 3) + (3 + 3))) R :=
    fun i => X (Fin.natAdd (3 * 3 + 3) (Fin.castAdd 3 i))
  let v : Fin 3 → MvPolynomial (Fin ((3 * 3 + 3) + (3 + 3))) R :=
    fun i => X (Fin.natAdd (3 * 3 + 3) (Fin.natAdd 3 i))
  Fin.append (A *ᵥ ω) (A *ᵥ v + crossProduct t (A *ᵥ ω))

end Catalogue
