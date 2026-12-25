import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanSpinFactors

/-! Over every field, the Jordan product of the spin factor `J(F^m)` has tensor rank at least its
dimension `m + 1`. The algebra is unital, so the products with the identity already give every
element, and the values of the product span the whole algebra; no associativity is used. -/

namespace JordanSpinFactors.R007006

open OpenTanuki Catalogue Module

/-- Over every field, the Jordan product of the spin factor `J(F^m)` has tensor rank at least `m +
1`: the spin factor `J(F^m) = F ⊕ F^m` is unital of dimension `m + 1`, so every element is the
product of the identity with itself. -/
theorem main (m : ℕ) (F : Type*) [Field F] :
    m + 1 ≤ bilinearRank (jordanSpinFactorProduct m F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanSpinFactors.isUnital m F)
  rw [finrank_eq_of_basis (JordanSpinFactors.basis m F)] at h
  exact h

end JordanSpinFactors.R007006
