import Catalogue.MatrixAlgebras

/-! Iterated matrix multiplication: M001466 (Iterated matrix multiplication).

The input consists of the `d` matrices `X_1, …, X_d` in `M_n(R)`, one after another, each with
its entries in row-major order, so that the entry `x^{(s)}_{ij}` of `X_s` is the variable of
index `(s - 1) n^2 + (i - 1) n + (j - 1)`, given by `finProdFinEquiv`. The output is the product
`X_1 X_2 ⋯ X_d` in `M_n(R)` (O000100), its entries in row-major order, the order of the basis
`MatrixAlgebras.basis`. -/

namespace Catalogue

open OpenTanuki MvPolynomial

/-- Iterated matrix multiplication of `d ≥ 1` matrices of size `n × n`: the entries
`z_{ij} := ∑ k_1, …, k_{d-1}, x^{(1)}_{i k_1} x^{(2)}_{k_1 k_2} ⋯ x^{(d)}_{k_{d-1} j}` of the
product `X_1 X_2 ⋯ X_d`, in row-major order, as polynomials in the entries of the factors. The
definition also accepts `n = 0` and `d = 0`, which the record excludes (for `d = 0` the empty
product is the identity matrix), and agrees with the record for `n, d ≥ 1`. -/
noncomputable def iteratedMatrixMultiplication (n d : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (d * (n * n))) R :=
  let factor : Fin d → Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d * (n * n))) R) :=
    fun s => Matrix.of fun i j => X (finProdFinEquiv (s, finProdFinEquiv (i, j)))
  vecOfMatrix (List.ofFn factor).prod

end Catalogue
