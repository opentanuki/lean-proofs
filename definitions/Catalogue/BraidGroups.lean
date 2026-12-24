import Catalogue.ArtinGroups

/-! The braid groups: O000878 (Braid groups).

The braid group `B_n` on `n` strands is the Artin group of the Coxeter matrix of type `A_{n-1}`
(Mathlib's `CoxeterMatrix.A (n - 1)`), with the generators `σ_1, …, σ_{n-1}` numbered from `0` and
the relations `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` and `σ_i σ_j = σ_j σ_i` for `|i - j| ≥ 2`. -/

namespace Catalogue

/-- The braid group `B_n` on `n` strands, the Artin group of the Coxeter matrix of type `A_{n-1}`. -/
abbrev BraidGroups (n : ℕ) : Type :=
  ArtinGroups (CoxeterMatrix.A (n - 1))

end Catalogue
