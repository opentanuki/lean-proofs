import Catalogue.MatrixAlgebras

/-! The Toeplitz-plus-Hankel matrix-vector product: M000108 (Toeplitz-plus-Hankel matrix-vector
product). The first input lists the diagonal values `t_{1-n}, …, t_{n-1}`, with `t_d` at index
`d + n - 1`, and then the antidiagonal values `h_4, …, h_{2n}`, with `h_s` at index
`2n - 1 + s - 4`, while `h_2 = h_3 = 0`. In the entry of row `i` and column `j` (from `0`) the
Toeplitz part has index `i + n - 1 - j`, and the Hankel part, `h_s` with `s = i + j + 2`, has index
`2n - 3 + i + j` when `i + j ≥ 2`. The definition needs `n ≥ 2`, as the record does. -/

namespace Catalogue

/-- The product `w := Mv` of the `n × n` Toeplitz-plus-Hankel matrix with entries
`t_{i-j} + h_{i+j}` over `R`, given by `t_{1-n}, …, t_{n-1}` and `h_4, …, h_{2n}` with
`h_2 = h_3 = 0`, and a vector `v ∈ R^n`: `w_i := ∑ j, (t_{i-j} + h_{i+j}) v_j`. -/
def toeplitzPlusHankelMatrixVectorProduct (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    (Fin (4 * n - 4) → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R
    (fun M v i => ∑ j : Fin n, (M ⟨i + (n - 1) - j, by omega⟩ +
      if h : 2 ≤ (i : ℕ) + j then M ⟨2 * n - 3 + i + j, by omega⟩ else 0) * v j)
    (fun M M' v => by
      funext i
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring)
    (fun c M v => by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring)
    (fun M v v' => by
      funext i
      simp [mul_add, Finset.sum_add_distrib])
    (fun c M v => by
      funext i
      simp [Finset.mul_sum, mul_left_comm])

end Catalogue
