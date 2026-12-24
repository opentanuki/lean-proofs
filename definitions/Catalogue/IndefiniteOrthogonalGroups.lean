import OpenTanuki.AlgebraicGroups.Classical

/-! The indefinite orthogonal groups and their group law: O000856 (Indefinite orthogonal groups) and
M002817 (Indefinite orthogonal group multiplication).

The indefinite orthogonal group `O(p, q)` over a commutative ring `R` is the isometry group of the
diagonal form `η = diag(1^p, (-1)^q)` with `p` entries `1` followed by `q` entries `-1`, the
framework's `indefiniteForm p q R`: its points over a commutative `R`-algebra `S` are the
`(p + q) × (p + q)` matrices `A` over `S` with `Aᵀ η A = η`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The indefinite orthogonal group `O(p, q)` over a commutative ring `R`, whose points over a
commutative `R`-algebra `S` are the matrices `A` with `Aᵀ η A = η` for `η = diag(1^p, (-1)^q)`. -/
noncomputable abbrev IndefiniteOrthogonalGroups (p q : ℕ) (R : Type u) [CommRing R] :
    MatrixAlgGroup.{u, v} R (p + q) :=
  MatrixAlgGroup.formIsometry.{u, v} (MatrixAlgGroup.indefiniteForm p q R)

/-- The group law of `O(p, q)`, the matrix product `(A, B) ↦ AB` on the entries of `A` and then of
`B`, each in row-major order. -/
noncomputable def indefiniteOrthogonalGroupMultiplication (p q : ℕ) (R : Type*) [CommRing R] :
    Fin ((p + q) * (p + q)) → MvPolynomial (Fin ((p + q) * (p + q) + (p + q) * (p + q))) R :=
  glMulPoly (p + q) R

end Catalogue
