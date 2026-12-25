import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MonomialAlgebrasRadicalCubeZero

/-! Over every field `F`, the commutator `x y - y x` of the monomial algebra `M(r, S)` with radical
cube zero has tensor rank at most `(1 + r + r²)²`. The algebra has dimension at most `1 + r + s`,
where the number `s` of words of length two in `S` is at most `r²`, and one product for each pair of
basis elements suffices. -/

namespace MonomialAlgebrasRadicalCubeZero.R008113

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every set `S` of `s` words of length two in `r` letters, with or
without identity, the commutator of `M(r, S)` has tensor rank at most `(1 + r + r²)²`. -/
theorem main (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (unital : Bool) (F : Type*) [Field F] :
    bilinearRank (monomialRadicalCubeZeroCommutator r s S unital F) ≤
      (1 + r + r * r) * (1 + r + r * r) := by
  have h := bilinearRank_le_finrank_mul_finrank (monomialRadicalCubeZeroCommutator r s S unital F)
  rw [finrank_eq_of_basis (Catalogue.MonomialAlgebrasRadicalCubeZero.basis r s S unital F)] at h
  have hs : s ≤ r * r := by
    simpa using Fintype.card_le_of_embedding S
  have hd : (if unital = true then 1 else 0) + r + s ≤ 1 + r + r * r := by
    split_ifs <;> omega
  exact h.trans (Nat.mul_le_mul hd hd)

end MonomialAlgebrasRadicalCubeZero.R008113
