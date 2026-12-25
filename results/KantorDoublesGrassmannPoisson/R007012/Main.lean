import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.KantorDoublesGrassmannPoisson

/-! Over every field, multiplication in the Kantor double `J(Γ_n)` of the Grassmann algebra on `n`
generators has tensor rank at least its dimension `2^(n+1)`. The algebra is unital, so the products
with the identity already give every element, and the values of the product span the whole algebra;
no associativity is used. -/

namespace KantorDoublesGrassmannPoisson.R007012

open OpenTanuki Catalogue Module

/-- Over every field, multiplication in the Kantor double `J(Γ_n)` of the Grassmann algebra on `n`
generators has tensor rank at least `2 ^ (n + 1)`: the Kantor double `J(Γ_n)` of the Grassmann
algebra on `n` generators is unital of dimension `2^(n+1)`, so every element is the product of the
identity with itself. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    2 ^ (n + 1) ≤ bilinearRank (kantorDoubleGrassmannMultiplication n F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (KantorDoublesGrassmannPoisson.isUnital n F)
  rw [finrank_eq_of_basis (KantorDoublesGrassmannPoisson.basis n F)] at h
  exact h

end KantorDoublesGrassmannPoisson.R007012
