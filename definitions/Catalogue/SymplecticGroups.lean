import OpenTanuki.AlgebraicGroups.Classical

/-! The symplectic groups and their group law: O000863 (Symplectic groups) and M002828 (Symplectic
group multiplication).

The symplectic group `Sp_{2n}` over a commutative ring `R` is the isometry group of the standard
alternating form with matrix `J = [[0, -1], [1, 0]]` in blocks of size `n` (the framework's
`symplecticForm n R`): its points over a commutative `R`-algebra `S` are the `2n × 2n` matrices `A`
over `S` with `Aᵀ J A = J`. Its inverse and conjugation are those of an isometry group,
`isometryGroupInverse` and `isometryGroupConjugation` with `B = J`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The symplectic group `Sp_{2n}` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the `2n × 2n` matrices `A` over `S` with `Aᵀ J A = J`. -/
noncomputable abbrev SymplecticGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R (n + n) :=
  MatrixAlgGroup.formIsometry.{u, v} (symplecticForm n R)

/-- The group law of `Sp_{2n}`, the matrix product `(A, B) ↦ AB` on the entries of `A` and then of
`B`, each in row-major order. -/
noncomputable def symplecticGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin ((n + n) * (n + n)) → MvPolynomial (Fin ((n + n) * (n + n) + (n + n) * (n + n))) R :=
  glMulPoly (n + n) R

end Catalogue
