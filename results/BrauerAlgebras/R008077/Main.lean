import OpenTanuki.Algebra.NaiveBounds
import Catalogue.BrauerAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the Brauer algebra `B_n(δ)` over `F` has
tensor rank at most `d²`: one product for each pair of basis elements of the algebra, which has
dimension `d = (2 n - 1)!! = (2 n)! / (2ⁿ n!)`. -/

namespace BrauerAlgebras.R008077

open OpenTanuki Catalogue Module Nat

/-- The number `(2 n - 1)!!` of Brauer diagrams on `n` strands, the dimension of `B_n(δ)`, is
`(2 n)! / (2^n n!)`. -/
theorem dim_eq (n : ℕ) : (2 * n - 1)‼ = Nat.factorial (2 * n) / (2 ^ n * Nat.factorial n) := by
  cases n with
  | zero => rfl
  | succ k =>
    have h : Nat.factorial (2 * (k + 1)) = (2 * (k + 1))‼ * (2 * (k + 1) - 1)‼ := by
      have := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at this
      rw [this, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    rw [h, Nat.doubleFactorial_two_mul, Nat.mul_div_cancel_left _ (by positivity)]

/-- Over every field `F`, the commutator `x y - y x` of the Brauer algebra `B_n(δ)` over `F` has
tensor rank at most `d²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (δ : F) :
    bilinearRank (brauerCommutator n F δ) ≤
      (Nat.factorial (2 * n) / (2 ^ n * Nat.factorial n)) * (Nat.factorial (2 * n) / (2 ^ n * Nat.factorial n)) := by
  have h := bilinearRank_le_finrank_mul_finrank (brauerCommutator n F δ)
  rw [finrank_eq_of_basis (Catalogue.BrauerAlgebras.basis n F δ)] at h
  rw [← dim_eq n]
  exact h

end BrauerAlgebras.R008077
