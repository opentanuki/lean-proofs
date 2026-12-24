import Catalogue.MetacyclicGroups

/-! O000709 (Semidihedral groups). The semidihedral group `SD_{2^n}` of order `2^n`, for `n ≥ 4`, is
the metacyclic group `⟨r, s | r^{2^{n-1}} = s^2 = 1, s r s⁻¹ = r^{2^{n-2}-1}⟩`, so in Lean it is
`MetacyclicGroups (2^(n-1)) 2 (2^(n-2) - 1) 0`, with the group structure from the congruence
`(2^{n-2} - 1)^2 ≡ 1 (mod 2^{n-1})`. -/

namespace Catalogue

/-- The semidihedral group `SD_{2^n}`: the metacyclic group with `m = 2^{n-1}`, `n = 2`,
`r = 2^{n-2} - 1`, and `t = 0`. -/
abbrev SemidihedralGroups (n : ℕ) : Type := MetacyclicGroups (2 ^ (n - 1)) 2 (2 ^ (n - 2) - 1) 0

namespace SemidihedralGroups

/-- The congruence `(2^{n-2} - 1)^2 ≡ 1 (mod 2^{n-1})` for `n ≥ 4`. -/
theorem sq_eq_one (n : ℕ) (hn : 4 ≤ n) :
    (((2 ^ (n - 2) - 1 : ℕ) : ZMod (2 ^ (n - 1))) ^ 2 = 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h1 : 1 ≤ 2 ^ (k + 4 - 2) := Nat.one_le_two_pow
  rw [Nat.cast_sub h1]
  have hz : ((2 : ZMod (2 ^ (k + 4 - 1)))) ^ (k + 4 - 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (k + 4 - 1))
  have e1 : k + 4 - 2 = k + 2 := by omega
  have e2 : k + 4 - 1 = k + 3 := by omega
  rw [e1] at h1 ⊢
  rw [e2] at hz ⊢
  have hx2 : ((2 : ZMod (2 ^ (k + 3)))) ^ (2 * (k + 2)) = 0 := by
    have e : ((2 : ZMod (2 ^ (k + 3)))) ^ (2 * (k + 2)) = 2 ^ (k + 3) * 2 ^ (k + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [e, hz, zero_mul]
  have h2x : (2 : ZMod (2 ^ (k + 3))) * 2 ^ (k + 2) = 0 := by
    rw [← pow_succ']; exact hz
  push_cast
  linear_combination hx2 - h2x

instance (n : ℕ) [h : Fact (4 ≤ n)] :
    Fact (((2 ^ (n - 2) - 1 : ℕ) : ZMod (2 ^ (n - 1))) ^ 2 = 1) := ⟨sq_eq_one n h.out⟩

instance (n : ℕ) : Fact (((0 : ℕ) : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) - 1 : ℕ) : ZMod (2 ^ (n - 1))) =
    ((0 : ℕ) : ZMod (2 ^ (n - 1)))) := ⟨by simp⟩

end SemidihedralGroups

end Catalogue
