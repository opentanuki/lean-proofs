import Catalogue.Support.Matrices

/-! The sparse matrix-vector product: M000104 (Sparse matrix-vector product). The support is a
function `S : Fin N → Fin m × Fin n`. The record asks for distinct positions; the definition accepts
any list of positions and agrees with the record when they are distinct. -/

namespace Catalogue

open OpenTanuki

/-- The product `w := Av` of an `m × n` matrix `A` over `R` that vanishes outside the positions `S`,
given by its entries `a_ij` with `(i, j) ∈ S` in the order of `S`, and a vector `v ∈ R^n`:
`w_i := ∑_{j : (i, j) ∈ S} a_ij v_j`. -/
def sparseMatrixVectorProduct (R : Type*) [CommRing R] (m n N : ℕ) (S : Fin N → Fin m × Fin n) :
    (Fin N → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin m → R) :=
  tensorBilin (sparseMatVecTensor R S)

/-- Entry `i` of the product sums `a v_j` over the coordinates `a` at positions `(i, j)`. -/
theorem sparseMatrixVectorProduct_apply (R : Type*) [CommRing R] (m n N : ℕ)
    (S : Fin N → Fin m × Fin n) (A : Fin N → R) (v : Fin n → R) (i : Fin m) :
    sparseMatrixVectorProduct R m n N S A v i =
      ∑ a, if (S a).1 = i then A a * v (S a).2 else 0 :=
  eval_sparseMatVecTensor S A v i

end Catalogue
