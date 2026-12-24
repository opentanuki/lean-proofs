import Catalogue.AffineGroups

/-! The special Euclidean groups and their maps: O000869 (Special Euclidean groups), M002842
(Special Euclidean group multiplication), M002843 (Special Euclidean group inverse), and M002844
(Special Euclidean group conjugation).

The special Euclidean group `SE(n)` over a commutative ring `R` is the affine extension of the
special orthogonal group `SO_n` (the framework's `(specialFormIsometry 1).affine`). A point is stored
by the entries of its rotation `A` in row-major order followed by its translation `b`. Since
`A⁻¹ = Aᵀ`, the inverse and conjugation are polynomial. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The special Euclidean group `SE(n)` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the matrices `[[A, b], [0, 1]]` with `Aᵀ A = 1`, `det A = 1`, and `b ∈ Sⁿ`. -/
noncomputable abbrev SpecialEuclideanGroups (n : ℕ) (R : Type u) [CommRing R] :
    MatrixAlgGroup.{u, v} R (n + 1) :=
  (MatrixAlgGroup.specialFormIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)).affine

/-- The group law of `SE(n)`, `(A, b)(A', b') := (AA', Ab' + b)`, on the coordinates of the first
motion followed by those of the second. -/
noncomputable def specialEuclideanGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin ((n * n + n) + (n * n + n))) R :=
  affineGroupMultiplication n R

/-- The inverse in `SE(n)`, `(A, b)⁻¹ := (Aᵀ, -Aᵀ b)`, on the coordinates of the motion. -/
noncomputable def specialEuclideanGroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin (n * n + n)) R :=
  let A := LieGroups.affineLinear R id
  let b := LieGroups.affineTranslation R id
  Fin.append (vecOfMatrix Aᵀ) (-(Aᵀ *ᵥ b))

/-- Conjugation in `SE(n)`, `(A, b)(A', b')(A, b)⁻¹ := (AA'Aᵀ, Ab' + b - AA'Aᵀ b)`, on the
coordinates of the conjugating motion followed by those of the conjugated motion. -/
noncomputable def specialEuclideanGroupConjugation (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin ((n * n + n) + (n * n + n))) R :=
  let A := LieGroups.affineLinear R (Fin.castAdd (n * n + n))
  let b := LieGroups.affineTranslation R (Fin.castAdd (n * n + n))
  let A' := LieGroups.affineLinear R (Fin.natAdd (n * n + n))
  let b' := LieGroups.affineTranslation R (Fin.natAdd (n * n + n))
  let M := A * A' * Aᵀ
  Fin.append (vecOfMatrix M) (A *ᵥ b' + b - M *ᵥ b)

end Catalogue
