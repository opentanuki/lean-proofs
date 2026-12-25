import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TemperleyLiebAlgebras
import Catalogue.Maps.TemperleyLiebCommutator

/-! Over every field `F`, the commutator `x y - y x` of the Temperley-Lieb algebra `TL_n(δ)` over
`F` has tensor rank at most `C_n²`: one product for each pair of basis elements of the algebra,
which has dimension `C_n = (2 n)! / (n! (n + 1)!)`. -/

namespace TemperleyLiebAlgebras.R008079

open OpenTanuki Catalogue Module

/-- The Catalan number `C_n`, the dimension of `TL_n(δ)`, is `(2 n)! / (n! (n + 1)!)`. -/
theorem dim_eq (n : ℕ) :
    catalan n = Nat.factorial (2 * n) / (Nat.factorial n * Nat.factorial (n + 1)) := by
  have h : Nat.factorial (2 * n) = catalan n * (Nat.factorial n * Nat.factorial (n + 1)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose,
      ← succ_mul_catalan_eq_centralBinom] at h1
    rw [← h1, Nat.factorial_succ]
    ring
  rw [h, Nat.mul_div_cancel _ (by positivity)]

/-- Over every field `F`, the commutator `x y - y x` of the Temperley-Lieb algebra `TL_n(δ)` over
`F` has tensor rank at most `C_n²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (δ : F) :
    bilinearRank (temperleyLiebCommutator n F δ) ≤
      (Nat.factorial (2 * n) / (Nat.factorial n * Nat.factorial (n + 1))) * (Nat.factorial (2 * n) / (Nat.factorial n * Nat.factorial (n + 1))) := by
  have h := bilinearRank_le_finrank_mul_finrank (temperleyLiebCommutator n F δ)
  rw [finrank_eq_of_basis (Catalogue.TemperleyLiebAlgebras.basis n F δ)] at h
  rw [← dim_eq n]
  exact h

end TemperleyLiebAlgebras.R008079
