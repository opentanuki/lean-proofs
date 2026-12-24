import OpenTanuki.AlgebraicGroups.Classical

/-! The orthogonal groups, their group law, and the inverse and conjugation of every isometry group
of a bilinear form: O000853 (Orthogonal groups), M002812 (Orthogonal group multiplication), M002810
(Inverse in an isometry group), and M002811 (Conjugation in an isometry group).

The orthogonal group `O_n` over a commutative ring `R` is the isometry group of the standard
symmetric bilinear form, the affine algebraic group whose points over a commutative `R`-algebra `S`
are the `n × n` matrices `A` over `S` with `Aᵀ A = 1`. More generally the isometry group of the
bilinear form with an invertible matrix `B` consists of the `A` with `Aᵀ B A = B`, whose inverse is
`B⁻¹ Aᵀ B`; the orthogonal, indefinite orthogonal, Lorentz, and symplectic groups are the cases of
the identity, `diag(1^p, (-1)^q)`, `diag(-1, 1, 1, 1)`, and the standard alternating form. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The orthogonal group `O_n` over a commutative ring `R`, the affine algebraic group whose points
over a commutative `R`-algebra `S` are the `n × n` matrices `A` over `S` with `Aᵀ A = 1`. -/
noncomputable abbrev OrthogonalGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.formIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)

/-- The group law of `O_n`, the matrix product `(A, B) ↦ AB` on the entries of `A` and then of
`B`, each in row-major order. -/
noncomputable def orthogonalGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  glMulPoly n R

/-- The `n × n` matrix with the row-major entries `v`. -/
def LieGroups.unvec {R : Type*} {n : ℕ} (v : Fin (n * n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => v (finProdFinEquiv (i, j))

/-- The inverse in the isometry group of the bilinear form with matrix `B`, the linear map
`A ↦ B⁻¹ Aᵀ B` on the entries of `A` in row-major order. -/
noncomputable def isometryGroupInverse (n : ℕ) (R : Type*) [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) : (Fin (n * n) → R) →ₗ[R] (Fin (n * n) → R) where
  toFun v := vecOfMatrix (B⁻¹ * (LieGroups.unvec v)ᵀ * B)
  map_add' v w := by
    have h : LieGroups.unvec (v + w) = LieGroups.unvec v + LieGroups.unvec w := rfl
    rw [h, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c v := by
    have h : LieGroups.unvec (c • v) = c • LieGroups.unvec v := rfl
    rw [h, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Conjugation in the isometry group of the bilinear form with matrix `B`,
`(A, C) ↦ A C B⁻¹ Aᵀ B`, on the entries of `A` and then of `C`, each in row-major order. -/
noncomputable def isometryGroupConjugation (n : ℕ) (R : Type*) [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) : Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  formConjPoly B

end Catalogue
