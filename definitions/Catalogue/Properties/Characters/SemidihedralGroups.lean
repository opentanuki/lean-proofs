import Catalogue.SemidihedralGroups
import Catalogue.Properties.Characters.MetacyclicGroups

/-! The complex characters of the semidihedral groups `SD_{2^n}` of order `2^n`, for `n ≥ 4`, of
record O000709, the metacyclic groups with `m = 2^{n-1}`, `n = 2`, `r = 2^{n-2} - 1`, and `t = 0`. The
generator `s` fixes the characters `ψ_x` of `⟨r⟩` with `x(2^{n-2} - 2) = 0`, which number
`gcd(2^{n-1}, 2^{n-2} - 2) = 2`, so `SD_{2^n}` has `2^{n-2} + 3` classes, `4` linear characters, and
`2^{n-2} - 1` characters of degree `2`. -/

namespace Catalogue.SemidihedralGroups

open OpenTanuki.RepresentationTheory

variable (n : ℕ) [hn : Fact (4 ≤ n)]

/-- The modulus `2^{n-1}` is not zero. -/
instance neZeroPow : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- In `ℤ/2^{n-1}`, the residue `r - 1` of `r = 2^{n-2} - 1` is `2^{n-2} - 2`. -/
theorem cast_sub_one :
    ((2 ^ (n - 2) - 1 : ℕ) : ZMod (2 ^ (n - 1))) - 1 = ((2 ^ (n - 2) - 2 : ℕ) : ZMod (2 ^ (n - 1))) := by
  have h4 : 4 ≤ 2 ^ (n - 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right two_pos (by have := hn.out; omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The number of `x ∈ ℤ/2^{n-1}` with `xr = x` is `gcd(2^{n-1}, 2^{n-2} - 2) = 2`. -/
theorem fixedCount_eq : MetacyclicGroups.fixedCount (2 ^ (n - 1)) (2 ^ (n - 2) - 1) = 2 := by
  rw [MetacyclicGroups.fixedCount_eq _ (Or.inl (cast_sub_one n))]
  obtain ⟨k, hk⟩ : ∃ k, n = k + 4 := ⟨n - 4, by have := hn.out; omega⟩
  subst hk
  have e1 : k + 4 - 1 = k + 2 + 1 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  rw [e1, e2]
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have h1 : 2 ^ (k + 2 + 1) = 2 * 2 ^ (k + 2) := by ring
  have h2 : 2 ^ (k + 2) - 2 = 2 * (2 ^ (k + 1) - 1) := by
    rw [Nat.mul_sub, pow_succ]
    ring_nf
  have hodd : Odd (2 ^ (k + 1) - 1) := by
    refine ⟨2 ^ k - 1, ?_⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  rw [h1, h2, Nat.gcd_mul_left, Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd), mul_one]

/-- Let `n ≥ 4`. Then the semidihedral group `SD_{2^n}` of order `2^n` has `2^{n-2} + 3` conjugacy
classes, and its irreducible complex characters are `4` of degree `1` and `2^{n-2} - 1` of
degree `2`. -/
theorem characterData :
    CharacterData (SemidihedralGroups n) (2 ^ (n - 2) + 3)
      (Multiset.replicate 4 1 + Multiset.replicate (2 ^ (n - 2) - 1) 2) := by
  have h := MetacyclicGroups.characterData (m := 2 ^ (n - 1)) (n := 2) (r := 2 ^ (n - 2) - 1)
    (t := 0) MetacyclicGroups.freeAction_two
  rw [fixedCount_eq] at h
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']
    congr 1
    have := hn.out
    omega
  have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
  have e1 : 2 * 2 + (2 ^ (n - 1) - 2) / 2 = 2 ^ (n - 2) + 3 := by omega
  have e2 : (2 ^ (n - 1) - 2) / 2 = 2 ^ (n - 2) - 1 := by omega
  rw [e1, e2] at h
  exact h

end Catalogue.SemidihedralGroups
