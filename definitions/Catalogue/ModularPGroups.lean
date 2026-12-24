import Catalogue.MetacyclicGroups

/-! O000710 (Modular p-groups). The modular `p`-group `M_{p^n}` of order `p^n`, for a prime `p` and
`n ≥ 3` (`n ≥ 4` when `p = 2`), is the metacyclic group
`⟨a, b | a^{p^{n-1}} = b^p = 1, b a b⁻¹ = a^{1 + p^{n-2}}⟩`, so in Lean it is
`MetacyclicGroups (p^(n-1)) p (1 + p^(n-2)) 0`, with the group structure from the congruence
`(1 + p^{n-2})^p ≡ 1 (mod p^{n-1})`. -/

namespace Catalogue

/-- The modular `p`-group `M_{p^n}`: the metacyclic group with `m = p^{n-1}`, `n = p`,
`r = 1 + p^{n-2}`, and `t = 0`. -/
abbrev ModularPGroups (p n : ℕ) : Type := MetacyclicGroups (p ^ (n - 1)) p (1 + p ^ (n - 2)) 0

namespace ModularPGroups

/-- In a commutative ring, `(1 + x)^k = 1 + k x` when `x^2 = 0`. -/
theorem one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) (k : ℕ) :
    (1 + x) ^ k = 1 + k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (k : R) * hx

/-- The congruence `(1 + p^{n-2})^p ≡ 1 (mod p^{n-1})` for `n ≥ 3`. -/
theorem pow_eq_one (p n : ℕ) (hn : 3 ≤ n) :
    ((1 + p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) ^ p = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e1 : k + 3 - 2 = k + 1 := by omega
  have e2 : k + 3 - 1 = k + 2 := by omega
  rw [e1, e2]
  have hz : ((p : ZMod (p ^ (k + 2)))) ^ (k + 2) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (k + 2))
  have hx : ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
    have e : ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = p ^ (k + 2) * p ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e, hz, zero_mul]
  push_cast
  rw [one_add_pow_of_sq_eq_zero hx, ← pow_succ', hz, add_zero]

instance (p n : ℕ) [h : Fact (3 ≤ n)] :
    Fact (((1 + p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) ^ p = 1) := ⟨pow_eq_one p n h.out⟩

instance (p n : ℕ) : Fact (((0 : ℕ) : ZMod (p ^ (n - 1))) * ((1 + p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) =
    ((0 : ℕ) : ZMod (p ^ (n - 1)))) := ⟨by simp⟩

end ModularPGroups

end Catalogue
