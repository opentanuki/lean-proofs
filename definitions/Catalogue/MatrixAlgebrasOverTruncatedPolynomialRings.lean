import Catalogue.Support.Matrices

/-! The matrix algebras over truncated polynomial rings and their maps: O000104 (Matrix algebras
over truncated polynomial rings), M000303 (Matrix multiplication over truncated polynomial rings),
M000647 (Matrix squaring), M000648 (Matrix commutator), M000038 (Matrix transpose), M000039 (Matrix
trace), M000649 (Matrix determinant), and M000650 (Matrix inverse over truncated polynomial rings).

The algebra is Mathlib's `Matrix (Fin n) (Fin n) (AdjoinRoot (X ^ d))` over `R`, with the basis
`t^k E_ij` ordered first by `k` and then by rows, `matrixBasisOver`, so that `t^k E_ij` has the
index `n² k + n i + j`. The trace and the determinant are elements of `R[t]/(t^d)`, the truncated
polynomial ring of record O000110, given with the basis `1, t, …, t^(d-1)`; the inverse is a
rational map over a field. -/

namespace Catalogue

open OpenTanuki Module Polynomial

/-- The truncated polynomial ring `R[t]/(t^d)`. -/
abbrev TruncatedCoefficients (d : ℕ) (R : Type*) [CommRing R] : Type _ :=
  AdjoinRoot (X ^ d : R[X])

/-- The basis `1, t, …, t^(d-1)` of `R[t]/(t^d)`. -/
noncomputable def TruncatedCoefficients.basis (d : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin d) R (TruncatedCoefficients d R) :=
  monicQuotientBasis (X ^ d) d (degree_X_pow_le d) (coeff_X_pow_self d)

/-- The algebra `M_n(R[t]/(t^d))` of `n × n` matrices whose entries are truncated polynomials of
length `d` over a commutative ring `R`, viewed as an algebra over `R`. -/
abbrev MatrixAlgebrasOverTruncatedPolynomialRings (n d : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Matrix (Fin n) (Fin n) (TruncatedCoefficients d R)

/-- The basis `t^k E_ij` of `M_n(R[t]/(t^d))`, ordered first by `k` and then by rows: the element
with index `n² k + n i + j` is `t^k E_ij`. -/
noncomputable def MatrixAlgebrasOverTruncatedPolynomialRings.basis (n d : ℕ) (R : Type*)
    [CommRing R] : Basis (Fin (d * (n * n))) R (MatrixAlgebrasOverTruncatedPolynomialRings n d R) :=
  matrixBasisOver (TruncatedCoefficients.basis d R) n

/-- Matrix multiplication over `R[t]/(t^d)`, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_{il,m} = ∑ j, ∑_{s ≤ m} x_{ij,s} y_{jl,m-s}`. -/
noncomputable def matrixMultiplicationOverTruncatedPolynomials (n d : ℕ) (R : Type*)
    [CommRing R] :
    MatrixAlgebrasOverTruncatedPolynomialRings n d R →ₗ[R]
      MatrixAlgebrasOverTruncatedPolynomialRings n d R →ₗ[R]
        MatrixAlgebrasOverTruncatedPolynomialRings n d R :=
  LinearMap.mul R (MatrixAlgebrasOverTruncatedPolynomialRings n d R)

/-- Matrix squaring `X ↦ Z := XX` over `R[t]/(t^d)`: the coordinates of `Z` in the basis `t^k E_ij`
as polynomials in the coordinates of `X`. -/
noncomputable def matrixSquaringOverTruncatedPolynomials (n d : ℕ) (R : Type*) [CommRing R] :
    Fin (d * (n * n)) → MvPolynomial (Fin (d * (n * n))) R :=
  diagonalPolynomial (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R)
    (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R)
    (LinearMap.mul R (MatrixAlgebrasOverTruncatedPolynomialRings n d R))

/-- The commutator `[X, Y] := XY - YX` of two `n × n` matrices over `R[t]/(t^d)`. -/
noncomputable def matrixCommutatorOverTruncatedPolynomials (n d : ℕ) (R : Type*)
    [CommRing R] :
    MatrixAlgebrasOverTruncatedPolynomialRings n d R →ₗ[R]
      MatrixAlgebrasOverTruncatedPolynomialRings n d R →ₗ[R]
        MatrixAlgebrasOverTruncatedPolynomialRings n d R :=
  LinearMap.mk₂ R (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- The transpose `(Xᵀ)_ij := x_ji` of an `n × n` matrix over `R[t]/(t^d)`. -/
noncomputable def matrixTransposeOverTruncatedPolynomials (n d : ℕ) (R : Type*) [CommRing R] :
    MatrixAlgebrasOverTruncatedPolynomialRings n d R →ₗ[R]
      MatrixAlgebrasOverTruncatedPolynomialRings n d R :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) R (TruncatedCoefficients d R)).toLinearMap

/-- The trace `tr(X) := ∑ i, x_ii ∈ R[t]/(t^d)` of an `n × n` matrix over `R[t]/(t^d)`. -/
noncomputable def matrixTraceOverTruncatedPolynomials (n d : ℕ) (R : Type*) [CommRing R] :
    MatrixAlgebrasOverTruncatedPolynomialRings n d R →ₗ[R] TruncatedCoefficients d R :=
  Matrix.traceLinearMap (Fin n) R (TruncatedCoefficients d R)

/-- The determinant `det(X) := ∑_π sgn(π) ∏ i, x_iπ(i)` of an `n × n` matrix over `R[t]/(t^d)`: its
coordinates in the basis `1, t, …, t^(d-1)` as polynomials in the coordinates of `X`. -/
noncomputable def matrixDeterminantOverTruncatedPolynomials (n d : ℕ) (R : Type*) [CommRing R] :
    Fin d → MvPolynomial (Fin (d * (n * n))) R :=
  quotientDeterminant R (X ^ d) d n (degree_X_pow_le d) (coeff_X_pow_self d)

/-- The inverse `X⁻¹ := det(X)⁻¹ adj(X)` of an `n × n` matrix over `F[t]/(t^d)` for a field `F`: its
coordinates in the basis `t^k E_ij` as rational functions of the coordinates of `X`. -/
noncomputable def matrixInverseOverTruncatedPolynomials (n d : ℕ) (F : Type*) [Field F] :
    Fin (d * (n * n)) → StraightLine.Division.RatFun (d * (n * n)) F :=
  quotientInverse F (X ^ d) d n (degree_X_pow_le d) (coeff_X_pow_self d)

end Catalogue
