import OpenTanuki.AlgebraicGroups.Classical

/-! The indefinite special orthogonal groups and their group law: O000857 (Indefinite special
orthogonal groups) and M002818 (Indefinite special orthogonal group multiplication).

The indefinite special orthogonal group `SO(p, q)` over a commutative ring `R` consists of the
points of determinant `1` of the isometry group of `η = diag(1^p, (-1)^q)`, the framework's
`indefiniteForm p q R`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The indefinite special orthogonal group `SO(p, q)` over a commutative ring `R`, whose points
over a commutative `R`-algebra `S` are the matrices `A` with `Aᵀ η A = η` and `det A = 1` for
`η = diag(1^p, (-1)^q)`. -/
noncomputable abbrev IndefiniteSpecialOrthogonalGroups (p q : ℕ) (R : Type u) [CommRing R] :
    MatrixAlgGroup.{u, v} R (p + q) :=
  MatrixAlgGroup.specialFormIsometry.{u, v} (MatrixAlgGroup.indefiniteForm p q R)

/-- The group law of `SO(p, q)`, the matrix product `(A, B) ↦ AB` on the entries of `A` and then
of `B`, each in row-major order. -/
noncomputable def indefiniteSpecialOrthogonalGroupMultiplication (p q : ℕ) (R : Type*) [CommRing R] :
    Fin ((p + q) * (p + q)) → MvPolynomial (Fin ((p + q) * (p + q) + (p + q) * (p + q))) R :=
  glMulPoly (p + q) R

end Catalogue
