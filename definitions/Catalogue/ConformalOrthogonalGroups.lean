import OpenTanuki.AlgebraicGroups.Affine

/-! The conformal orthogonal groups and their maps: O000867 (Conformal orthogonal groups), M002837
(Conformal orthogonal group multiplication), and M002838 (Conformal orthogonal group inverse).

The conformal orthogonal group `CO_n` over a commutative ring `R` is the affine algebraic group
whose points over a commutative `R`-algebra `S` are the invertible `n × n` matrices `A` over `S`
for which `Aᵀ A` is a scalar matrix `λ(A) 1`, with the multiplier `λ(A) = ∑_k A_k1²`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The conformal orthogonal group `CO_n` over a commutative ring `R`, whose points over a
commutative `R`-algebra `S` are the invertible `n × n` matrices `A` over `S` with `Aᵀ A` scalar. -/
noncomputable abbrev ConformalOrthogonalGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.conformalOrthogonal.{u, v} n

/-- The group law of `CO_n`, the matrix product `(A, B) ↦ AB` on the entries of `A` and then of
`B`, each in row-major order. -/
noncomputable def conformalOrthogonalGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  glMulPoly n R

/-- The inverse in `CO_n` over a field `F`, `A ↦ λ(A)⁻¹ Aᵀ` with the multiplier
`λ(A) = ∑_k A_k1²`, as rational functions of the entries of `A` in row-major order. -/
noncomputable def conformalOrthogonalGroupInverse (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Fin (n * n) → StraightLine.Division.RatFun (n * n) F :=
  let A := matrixVariables F (n := n) id
  fun i => algebraMap _ _ (vecOfMatrix A.transpose i) / algebraMap _ _ (∑ k, A k 0 ^ 2)

end Catalogue
