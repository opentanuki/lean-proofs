import Catalogue.MatrixAlgebras

/-! The Toeplitz matrix-vector product: M000106 (Toeplitz matrix-vector product). The diagonal value
`t_d`, `1 - n ≤ d ≤ m - 1`, is the coordinate with index `d + n - 1` of the first input, so that the
entry of the matrix in row `i` and column `j` (from `0`) has index `i + n - 1 - j`. -/

namespace Catalogue

/-- The product `w := Tv` of the `m × n` Toeplitz matrix `T = (t_{i-j})` over `R`, given by its
diagonal values `t_{1-n}, …, t_{m-1}`, and a vector `v ∈ R^n`: `w_i := ∑ j, t_{i-j} v_j`. -/
def toeplitzMatrixVectorProduct (R : Type*) [CommRing R] (m n : ℕ) :
    (Fin (m + n - 1) → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin m → R) :=
  LinearMap.mk₂ R (fun t v i => ∑ j : Fin n, t ⟨i + (n - 1) - j, by omega⟩ * v j)
    (fun t t' v => by
      funext i
      simp [add_mul, Finset.sum_add_distrib])
    (fun c t v => by
      funext i
      simp [Finset.mul_sum, mul_assoc])
    (fun t v v' => by
      funext i
      simp [mul_add, Finset.sum_add_distrib])
    (fun c t v => by
      funext i
      simp [Finset.mul_sum, mul_left_comm])

end Catalogue
