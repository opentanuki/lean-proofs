import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ChengKacJordanSuperalgebras

/-! Over every field `F`, multiplication in the Cheng–Kac Jordan superalgebra `JCK(Z, δ)`
over `Z = F[t]/(t^p)` has tensor rank at most `(8 p)²`: expanding both factors in the
basis `t^k b` of size `8 p` writes the product with one multiplication for each pair of basis elements. -/

namespace ChengKacJordanSuperalgebras.R009013

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `JCK(Z, δ)` with `Z = F[t]/(t^p)` has tensor
rank at most `(8 p)²`. -/
theorem main (p : ℕ) (F : Type*) [Field F] :
    bilinearRank (chengKacSuperalgebraMultiplication p F) ≤ (8 * p) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := ChengKacJordanSuperalgebras p F)
  rw [finrank_eq_of_basis (ChengKacJordanSuperalgebras.basis p F), ← pow_two] at h
  exact h

end ChengKacJordanSuperalgebras.R009013
