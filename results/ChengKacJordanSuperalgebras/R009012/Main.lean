import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.ChengKacJordanSuperalgebras

/-! Over every field `F`, multiplication in the Cheng–Kac Jordan superalgebra
`JCK(Z, δ)` over `Z = F[t]/(t^p)` has tensor rank at least its dimension `8 p`. The superalgebra
has an identity, so the products with it give every element, and the values of the product span
the whole algebra; no associativity is used. -/

namespace ChengKacJordanSuperalgebras.R009012

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `JCK(Z, δ)` with `Z = F[t]/(t^p)`, of
dimension `8 p` with the basis `t^k b`, has tensor rank at least `8 p`. -/
theorem main (p : ℕ) (F : Type*) [Field F] :
    8 * p ≤ bilinearRank (chengKacSuperalgebraMultiplication p F) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h := finrank_le_algebraRank_of_isUnital (F := F)
      (ChengKacJordanSuperalgebras.isUnital hp F)
    rw [finrank_eq_of_basis (ChengKacJordanSuperalgebras.basis p F)] at h
    exact h

end ChengKacJordanSuperalgebras.R009012
