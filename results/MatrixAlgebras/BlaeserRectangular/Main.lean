import OpenTanuki.Standard.BlaeserRectangular

/-! Bläser's lower bound for rectangular matrices: for `3 ≤ m ≤ n`, the product of an `m × n`
matrix and an `n × m` matrix has tensor rank at least `2mn + 2m − n − 2` over every field. -/

namespace MatrixAlgebras.BlaeserRectangular

open OpenTanuki

universe u

/-- Over every field, for `3 ≤ m ≤ n`, the matrix multiplication tensor `⟨m, n, m⟩` has rank at
least `2mn + 2m − n − 2`. -/
theorem main (F : Type u) [Field F] (m n : ℕ) (hm : 3 ≤ m) (hmn : m ≤ n) :
    (2 * m * n + 2 * m - n - 2 : ℤ) ≤ tensorRank (Tensor.matMul m n m : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_rectangular F m n hm hmn
  obtain ⟨r, hr⟩ : ∃ r, tensorRank (Tensor.matMul m n m : Tensor _ _ _ F) = r := ⟨_, rfl⟩
  rw [hr] at h ⊢
  have hk : (2 * m * n : ℤ) = ((m * n : ℕ) : ℤ) * 2 := by
    push_cast
    ring
  have hn : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  rw [hk]
  generalize m * n = k at h hn ⊢
  omega

end MatrixAlgebras.BlaeserRectangular
