import Catalogue.ModularPGroups
import Catalogue.Properties.Characters.MetacyclicGroups

/-! The complex characters of the modular `p`-groups `M_{p^n}` of order `p^n`, for a prime `p` and
`n ≥ 3`, of record O000710, the metacyclic groups with `m = p^{n-1}`, `n = p`, `r = 1 + p^{n-2}`,
and `t = 0`. Since the index `p` is prime, `b` moves every character of `⟨a⟩` that it does not fix
in an orbit of size `p`. It fixes the characters `ψ_x` with `x p^{n-2} = 0`, which number
`gcd(p^{n-1}, p^{n-2}) = p^{n-2}`, so `M_{p^n}` has `p^{n-1}` linear characters and
`p^{n-3}(p - 1)` characters of degree `p`, and `p^{n-1} + p^{n-3}(p - 1)` conjugacy classes. -/

namespace Catalogue.ModularPGroups

open OpenTanuki.RepresentationTheory

variable (p n : ℕ) [hp : Fact p.Prime] [hn : Fact (3 ≤ n)]

/-- The index `p` is not zero. -/
instance neZeroP : NeZero p := ⟨hp.out.ne_zero⟩

/-- The modulus `p^{n-1}` is not zero. -/
instance neZeroPow : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

omit hn in
/-- The number of `x ∈ ℤ/p^{n-1}` with `xr = x` is `gcd(p^{n-1}, p^{n-2}) = p^{n-2}`. -/
theorem fixedCount_eq : MetacyclicGroups.fixedCount (p ^ (n - 1)) (1 + p ^ (n - 2)) = p ^ (n - 2) := by
  rw [MetacyclicGroups.fixedCount_eq (p ^ (n - 2)) (Or.inl (by push_cast; ring))]
  exact Nat.gcd_eq_right (pow_dvd_pow p (by omega))

/-- Let `p` be a prime and `n ≥ 3`. Then the modular `p`-group `M_{p^n}` of order `p^n` has
`p^{n-1} + p^{n-3}(p - 1)` conjugacy classes, and its irreducible complex characters are `p^{n-1}`
of degree `1` and `p^{n-3}(p - 1)` of degree `p`. -/
theorem characterData :
    CharacterData (ModularPGroups p n) (p ^ (n - 1) + p ^ (n - 3) * (p - 1))
      (Multiset.replicate (p ^ (n - 1)) 1 + Multiset.replicate (p ^ (n - 3) * (p - 1)) p) := by
  have h := MetacyclicGroups.characterData (m := p ^ (n - 1)) (n := p) (r := 1 + p ^ (n - 2))
    (t := 0) (MetacyclicGroups.freeAction_of_prime hp.out)
  rw [fixedCount_eq] at h
  have hp0 : 0 < p := hp.out.pos
  have h1 : p ^ (n - 2) * p = p ^ (n - 1) := by
    rw [← pow_succ]
    congr 1
    have := hn.out
    omega
  have h2 : (p ^ (n - 1) - p ^ (n - 2)) / p = p ^ (n - 3) * (p - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by have := hn.out; omega⟩
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e2 : k + 3 - 2 = k + 1 := by omega
    have e3 : k + 3 - 3 = k := by omega
    rw [e1, e2, e3]
    have : p ^ (k + 2) - p ^ (k + 1) = p * (p ^ k * (p - 1)) := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_one]
      ring_nf
    rw [this, Nat.mul_div_cancel_left _ hp0]
  rw [h1, h2] at h
  exact h

end Catalogue.ModularPGroups
