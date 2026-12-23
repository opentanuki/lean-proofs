import Catalogue.Support.Matrices

/-! The product of a displacement-structured matrix and a dense matrix: M000223 (Product of a
displacement-structured matrix and a dense matrix). The displacement operator is a parameter given
as a linear equivalence of the `n × n` matrices, so the definition accepts every invertible linear
operator, which is wider than the record: the record allows only the Sylvester operators
`A ↦ MA - AN` (`sylvesterDisplacement`) and the Stein operators `A ↦ A - MAN`
(`steinDisplacement`). An invertible operator of either kind enters as the linear equivalence made
from it and its inverse, as the tests do for one Sylvester and one Stein operator. -/

namespace Catalogue

open OpenTanuki

/-- The Sylvester displacement operator `A ↦ MA - AN` on the `n × n` matrices over `K`. -/
def sylvesterDisplacement (K : Type*) [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
  (mulLinearMap K M) - (mulLinearMap K).flip N

/-- The Stein displacement operator `A ↦ A - MAN` on the `n × n` matrices over `K`. -/
def steinDisplacement (K : Type*) [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
  LinearMap.id - ((mulLinearMap K).flip N).comp (mulLinearMap K M)

/-- The product `C := AB` over a field `K` of the `n × n` matrix `A := L⁻¹(GHᵀ)`, whose displacement
`L(A)` is `GHᵀ` for the generators `G` and `H` of size `n × α`, with a dense `n × p` matrix `B`, all
given by their entries in row-major order: a trilinear map of `G`, `H`, and `B`. -/
def displacementStructuredMatrixTimesDenseMatrix (K : Type*) [Field K] (n α p : ℕ)
    (L : Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K) :
    (Fin (n * α) → K) →ₗ[K] (Fin (n * α) → K) →ₗ[K] (Fin (n * p) → K) →ₗ[K] (Fin (n * p) → K) :=
  ((mulLinearMap K).compl₁₂ (denseOfCoordsₗ K n α)
      ((Matrix.transposeLinearEquiv (Fin n) (Fin α) K K).toLinearMap ∘ₗ
        denseOfCoordsₗ K n α)).compr₂
    ((((mulLinearMap K).compl₂ (denseOfCoordsₗ K n p)).compr₂ (vecOfMatrixₗ K n p)).comp
      L.symm.toLinearMap)

/-- The map sends `G`, `H`, and `B` to the entries of `L⁻¹(GHᵀ) B` in row-major order. -/
theorem displacementStructuredMatrixTimesDenseMatrix_apply (K : Type*) [Field K] (n α p : ℕ)
    (L : Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K) (G H : Fin (n * α) → K)
    (B : Fin (n * p) → K) :
    displacementStructuredMatrixTimesDenseMatrix K n α p L G H B =
      vecOfMatrix (L.symm (denseOfCoords n α G * (denseOfCoords n α H).transpose) *
        denseOfCoords n p B) :=
  rfl

end Catalogue
