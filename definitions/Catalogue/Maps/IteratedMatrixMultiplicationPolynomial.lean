import Catalogue.MatrixAlgebras

/-! The iterated matrix multiplication polynomial: M001467 (Iterated matrix multiplication
polynomial). The entry in the first row and column needs `n ≥ 1`, which the definition takes as the
hypothesis `hn`. The record asks for `d ≥ 1`; the definition also covers `d = 0`, where the empty
product is the identity matrix and the polynomial is `1`. -/

namespace Catalogue

open MvPolynomial

/-- The iterated matrix multiplication polynomial `IMM_{n,d}`, the entry in the first row and column
of the product `X_1 X_2 ⋯ X_d` of `d` matrices in `M_n(R)`, whose variables are the entries of
`X_1, …, X_d`, one matrix after another, each in row-major order: the entry of `X_(s+1)` in row `i`
and column `j` is the variable `X (n² s + n i + j)`. -/
noncomputable def iteratedMatrixMultiplicationPolynomial (n d : ℕ) (R : Type*) [CommRing R]
    (hn : 0 < n) : Fin 1 → MvPolynomial (Fin (d * (n * n))) R :=
  fun _ => (List.ofFn fun s : Fin d =>
    (Matrix.of fun i j => X (finProdFinEquiv (s, finProdFinEquiv (i, j))) :
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d * (n * n))) R))).prod ⟨0, hn⟩ ⟨0, hn⟩

end Catalogue
