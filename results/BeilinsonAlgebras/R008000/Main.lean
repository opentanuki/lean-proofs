import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.BeilinsonAlgebras

/-! Over every field `F`, multiplication in the Beilinson algebra `B(ℓ, m)` over `F`, for `m ≥ 1`,
has tensor rank at least `d`. The algebra is unital of dimension
`d = ∑_{k ≤ ℓ} (ℓ + 1 - k) C(m + k - 1, k)`, so every element is the product of the identity with
itself, and the values of multiplication span the whole algebra. -/

namespace BeilinsonAlgebras.R008000

open OpenTanuki Catalogue Module

/-- For `m ≥ 1`, the number `∑_{k ≤ ℓ} (ℓ + 1 - k) C(m + k - 1, k)` of paths in the Beilinson
quiver, the dimension of `B(ℓ, m)`, written with factorials. -/
theorem dim_eq (ℓ m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k =
      ∑ k ∈ Finset.range (ℓ + 1), (ℓ + 1 - k) *
        (Nat.factorial (m + k - 1) / (Nat.factorial k * Nat.factorial (m - 1))) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ m + k - 1),
    show m + k - 1 - k = m - 1 by omega]

/-- Over every field `F`, multiplication in the Beilinson algebra `B(ℓ, m)` over `F`, for `m ≥ 1`,
has tensor rank at least `d`. -/
theorem main (ℓ m : ℕ) (hm : 1 ≤ m) (F : Type*) [Field F] :
    ∑ k ∈ Finset.range (ℓ + 1), (ℓ + 1 - k) * (Nat.factorial (m + k - 1) / (Nat.factorial k * Nat.factorial (m - 1))) ≤
      bilinearRank (beilinsonMultiplication ℓ m F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Catalogue.BeilinsonAlgebras.isUnital ℓ m F)
  rw [finrank_eq_of_basis (Catalogue.BeilinsonAlgebras.basis ℓ m F)] at h
  rw [← dim_eq ℓ m hm]
  exact h

end BeilinsonAlgebras.R008000
