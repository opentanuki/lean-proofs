import Catalogue.MatrixAlgebras

/-! The Hankel matrix-vector product: M000107 (Hankel matrix-vector product). The antidiagonal value
`h_s`, `2 ≤ s ≤ m + n`, is the coordinate with index `s - 2` of the first input, so that the entry
of the matrix in row `i` and column `j` (from `0`) has index `i + j`. -/

namespace Catalogue

/-- The product `w := Hv` of the `m × n` Hankel matrix `H = (h_{i+j})` over `R`, given by its
antidiagonal values `h_2, …, h_{m+n}`, and a vector `v ∈ R^n`: `w_i := ∑ j, h_{i+j} v_j`. -/
def hankelMatrixVectorProduct (R : Type*) [CommRing R] (m n : ℕ) :
    (Fin (m + n - 1) → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin m → R) :=
  LinearMap.mk₂ R (fun h v i => ∑ j : Fin n, h ⟨i + j, by omega⟩ * v j)
    (fun h h' v => by
      funext i
      simp [add_mul, Finset.sum_add_distrib])
    (fun c h v => by
      funext i
      simp [Finset.mul_sum, mul_assoc])
    (fun h v v' => by
      funext i
      simp [mul_add, Finset.sum_add_distrib])
    (fun c h v => by
      funext i
      simp [Finset.mul_sum, mul_left_comm])

end Catalogue
