import Catalogue.MatrixAlgebras

/-! The multilevel structured matrix-vector product: M000109 (Multilevel structured matrix-vector
product). The levels are given by their sizes `k j`, the numbers `P j` of their spanning matrices,
and the matrices `B j r`, for `j : Fin s`. An index of `Fin (∏ j, k j)` or of `Fin (∏ j, P j)`
stands for the tuple of its digits in the mixed radix with the first level most significant,
`mixedRadixDigit`, which is the order of the rows and columns of a Kronecker product and the
lexicographic order of the coefficients. The record asks for `s ≥ 1` levels whose matrices span
the structured matrices of each level; the definition takes any `s`, including `s = 0`, and any
matrices `B j r`. -/

namespace Catalogue

open Finset

/-- The digit of level `j` of an index `u` in the mixed radix with digits in `Fin (k 0)`, …,
`Fin (k (s - 1))`, the first level most significant: `(u / ∏_{l > j} k l) mod k j`. -/
def mixedRadixDigit {s : ℕ} (k : Fin s → ℕ) (u : Fin (∏ j, k j)) (j : Fin s) : Fin (k j) :=
  ⟨(u / ∏ l ∈ univ.filter (j < ·), k l) % k j, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    have hu := u.2
    have h0 : ∏ j, k j = 0 := prod_eq_zero (mem_univ j) h
    omega)⟩

/-- The product `w := Av` of the `N × N` matrix `A := ∑_r c_r B^(1)_{r_1} ⊗ ⋯ ⊗ B^(s)_{r_s}`,
`N := k_1 ⋯ k_s`, with its coefficients `c_r` for `r = (r_1, …, r_s)` in lexicographic order and `⊗`
the Kronecker product, and a vector `v ∈ R^N`: the entry `(u, w)` of `A` is
`∑_r c_r ∏ j, (B^(j)_{r_j})_{u_j w_j}` for the digits `u_j` and `w_j` of `u` and `w`. -/
def multilevelStructuredMatrixVectorProduct (R : Type*) [CommRing R] (s : ℕ) (k P : Fin s → ℕ)
    (B : (j : Fin s) → Fin (P j) → Matrix (Fin (k j)) (Fin (k j)) R) :
    (Fin (∏ j, P j) → R) →ₗ[R] (Fin (∏ j, k j) → R) →ₗ[R] (Fin (∏ j, k j) → R) :=
  LinearMap.mk₂ R
    (fun c v u => ∑ r : Fin (∏ j, P j), ∑ w : Fin (∏ j, k j),
      c r * (∏ j, B j (mixedRadixDigit P r j) (mixedRadixDigit k u j) (mixedRadixDigit k w j)) *
        v w)
    (fun c c' v => by
      funext u
      simp [add_mul, Finset.sum_add_distrib])
    (fun t c v => by
      funext u
      simp [Finset.mul_sum, mul_assoc])
    (fun c v v' => by
      funext u
      simp [mul_add, Finset.sum_add_distrib])
    (fun t c v => by
      funext u
      simp [Finset.mul_sum, mul_left_comm])

end Catalogue
