import Catalogue.Support.Matrices

/-! The matrix algebras over field extensions and their maps: O000105 (Matrix algebras over field
extensions), M000304 (Matrix multiplication over field extensions), M000651 (Matrix squaring),
M000652 (Matrix commutator), M000040 (Matrix transpose), M000041 (Matrix trace), M000653 (Matrix
determinant), and M000654 (Matrix inverse over field extensions).

For a polynomial `g` over a field `K`, monic of degree `d` (the hypotheses `hdeg` and `hcoeff` of
the basis and of the maps that use it), the algebra is Mathlib's
`Matrix (Fin n) (Fin n) (AdjoinRoot g)` over `K`, with the basis `y^k E_ij` ordered first by `k` and
then by rows, `matrixBasisOver`, so that `y^k E_ij` has the index `n² k + n i + j`. The record asks
`g` to be monic and irreducible, so that `L := K[y]/(g)` is a field; the definitions do not use
irreducibility and agree with the record when it holds, and the multiplication, the commutator, the
transpose, and the trace take any polynomial `g`, monic or not. The trace and the determinant are
elements of `L`, the determinant given with the basis `1, y, …, y^(d-1)`; the inverse is a rational
map over `K`, the formula `quotientInverseAt` at the variables. -/

namespace Catalogue

open OpenTanuki Module Polynomial

/-- The algebra `M_n(L)` of `n × n` matrices over `L := K[y]/(g)`, viewed as an algebra over the
field `K`; its dimension over `K` is `n² d` for `g` of degree `d`. -/
abbrev MatrixAlgebrasOverFieldExtensions (n : ℕ) (K : Type*) [Field K] (g : K[X]) : Type _ :=
  Matrix (Fin n) (Fin n) (AdjoinRoot g)

/-- The basis `y^k E_ij` of `M_n(L)` over `K`, ordered first by `k` and then by rows: the element
with index `n² k + n i + j` is `y^k E_ij`. -/
noncomputable def MatrixAlgebrasOverFieldExtensions.basis (n d : ℕ) (K : Type*) [Field K]
    (g : K[X]) (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    Basis (Fin (d * (n * n))) K (MatrixAlgebrasOverFieldExtensions n K g) :=
  matrixBasisOver (monicQuotientBasis g d hdeg hcoeff) n

/-- Matrix multiplication over `L = K[y]/(g)`, the bilinear map `(X, Y) ↦ XY` over `K`, with each
product of entries reduced modulo `g`, for any polynomial `g`. -/
noncomputable def matrixMultiplicationOverFieldExtensions (n : ℕ) (K : Type*) [Field K]
    (g : K[X]) :
    MatrixAlgebrasOverFieldExtensions n K g →ₗ[K] MatrixAlgebrasOverFieldExtensions n K g →ₗ[K]
      MatrixAlgebrasOverFieldExtensions n K g :=
  LinearMap.mul K (MatrixAlgebrasOverFieldExtensions n K g)

/-- Matrix squaring `X ↦ Z := XX` over `L`: the coordinates of `Z` in the basis `y^k E_ij` as
polynomials over `K` in the coordinates of `X`. -/
noncomputable def matrixSquaringOverFieldExtensions (n d : ℕ) (K : Type*) [Field K] (g : K[X])
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    Fin (d * (n * n)) → MvPolynomial (Fin (d * (n * n))) K :=
  diagonalPolynomial (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)
    (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)
    (LinearMap.mul K (MatrixAlgebrasOverFieldExtensions n K g))

/-- The commutator `[X, Y] := XY - YX` of two `n × n` matrices over `L`, for any polynomial `g`. -/
noncomputable def matrixCommutatorOverFieldExtensions (n : ℕ) (K : Type*) [Field K]
    (g : K[X]) :
    MatrixAlgebrasOverFieldExtensions n K g →ₗ[K] MatrixAlgebrasOverFieldExtensions n K g →ₗ[K]
      MatrixAlgebrasOverFieldExtensions n K g :=
  LinearMap.mk₂ K (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- The transpose `(Xᵀ)_ij := x_ji` of an `n × n` matrix over `L`, for any polynomial `g`. -/
noncomputable def matrixTransposeOverFieldExtensions (n : ℕ) (K : Type*) [Field K] (g : K[X]) :
    MatrixAlgebrasOverFieldExtensions n K g →ₗ[K] MatrixAlgebrasOverFieldExtensions n K g :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) K (AdjoinRoot g)).toLinearMap

/-- The trace `tr(X) := ∑ i, x_ii ∈ L` of an `n × n` matrix over `L`, for any polynomial `g`. -/
noncomputable def matrixTraceOverFieldExtensions (n : ℕ) (K : Type*) [Field K] (g : K[X]) :
    MatrixAlgebrasOverFieldExtensions n K g →ₗ[K] AdjoinRoot g :=
  Matrix.traceLinearMap (Fin n) K (AdjoinRoot g)

/-- The determinant `det(X) := ∑_π sgn(π) ∏ i, x_iπ(i) ∈ L` of an `n × n` matrix over `L`: its
coordinates in the basis `1, y, …, y^(d-1)` as polynomials over `K` in the coordinates of `X`. -/
noncomputable def matrixDeterminantOverFieldExtensions (n d : ℕ) (K : Type*) [Field K] (g : K[X])
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    Fin d → MvPolynomial (Fin (d * (n * n))) K :=
  quotientDeterminant K g d n hdeg hcoeff

/-- The inverse `X⁻¹ := det(X)⁻¹ adj(X)` of an `n × n` matrix over `L`: its coordinates in the basis
`y^k E_ij` as rational functions over `K` of the coordinates of `X`. -/
noncomputable def matrixInverseOverFieldExtensions (n d : ℕ) (K : Type*) [Field K] (g : K[X])
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    Fin (d * (n * n)) → StraightLine.Division.RatFun (d * (n * n)) K :=
  quotientInverse K g d n hdeg hcoeff

end Catalogue
