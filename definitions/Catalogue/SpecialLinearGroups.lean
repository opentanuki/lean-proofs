import OpenTanuki.AlgebraicGroups.Classical

/-! The special linear groups and their maps: O000851 (Special linear groups), M002805 (Special
linear group multiplication), M002806 (Special linear group inverse), and M002807 (Special linear
group conjugation).

The special linear group `SL_n` over a commutative ring `R` is the affine algebraic group whose
points over a commutative `R`-algebra `S` are the `n × n` matrices over `S` of determinant `1`.
A point has the coordinates of its entries in row-major order. The group law is the matrix
product, the inverse is the adjugate, and conjugation is `(A, B) ↦ A B adj(A)`, the framework's
`glMulPoly`, `slInvPoly`, and `slConjPoly`, with their evaluation theorems `eval_slMulPoly`,
`eval_slInvPoly`, and `eval_slConjPoly`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The special linear group `SL_n` over a commutative ring `R`, the affine algebraic group whose
points over a commutative `R`-algebra `S` are the `n × n` matrices over `S` with determinant `1`. -/
noncomputable abbrev SpecialLinearGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.specialLinear.{u, v} R n

/-- The group law of `SL_n`, the matrix product `(A, B) ↦ AB` on the entries of `A` and then of
`B`, each in row-major order. -/
noncomputable def specialLinearGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  glMulPoly n R

/-- The inverse in `SL_n`, the adjugate `A ↦ adj(A)`, on the entries of `A` in row-major order. -/
noncomputable def specialLinearGroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n)) R :=
  slInvPoly n R

/-- Conjugation in `SL_n`, `(A, B) ↦ A B adj(A)`, on the entries of `A` and then of `B`. -/
noncomputable def specialLinearGroupConjugation (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  slConjPoly n R

end Catalogue
