import OpenTanuki.AlgebraicGroups.Classical

/-! The rotation group and its maps: O000855 (Rotation group SO(3)), M002815 (Rotation group
multiplication), and M002816 (Rotation group adjoint action).

The rotation group `SO(3)` over a commutative ring `R` is the special orthogonal group of `3 × 3`
matrices, whose points over a commutative `R`-algebra `S` are the matrices `A` with `Aᵀ A = 1` and
`det A = 1`. Its adjoint action on `so(3)_R`, written in the basis `L_1, L_2, L_3` of the vectors of
the cross product, is the action `ω ↦ A ω` on vectors. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The rotation group `SO(3)` over a commutative ring `R`, the affine algebraic group whose points
over a commutative `R`-algebra `S` are the `3 × 3` matrices `A` over `S` with `Aᵀ A = 1` and
`det A = 1`. -/
noncomputable abbrev RotationGroup (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R 3 :=
  MatrixAlgGroup.specialFormIsometry.{u, v} (1 : Matrix (Fin 3) (Fin 3) R)

/-- The composition of rotations, the matrix product `(A, B) ↦ AB` on the nine entries of `A` and
then of `B`, each in row-major order. -/
noncomputable def rotationGroupMultiplication (R : Type*) [CommRing R] :
    Fin (3 * 3) → MvPolynomial (Fin (3 * 3 + 3 * 3)) R :=
  glMulPoly 3 R

/-- The adjoint action of `SO(3)` on `so(3)_R`, `(A, ω) ↦ A ω`, on the nine entries of `A` in
row-major order followed by the coordinates of `ω` in the basis `L_1, L_2, L_3`. -/
noncomputable def rotationGroupAdjointAction (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial (Fin (3 * 3 + 3)) R :=
  fun i => ∑ j, matrixVariables R (n := 3) (Fin.castAdd 3) i j * X (Fin.natAdd (3 * 3) j)

end Catalogue
