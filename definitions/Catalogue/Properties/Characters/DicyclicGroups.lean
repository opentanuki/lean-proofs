import Catalogue.GeneralizedQuaternionGroups
import Catalogue.Properties.Characters.MetacyclicGroups

/-! The complex characters of the dicyclic groups `Dic_n` of order `4n` of record O000707 and of the
generalized quaternion groups `Q_{2^n} = Dic_{2^{n-2}}` of record O000708. The group `Dic_n` is the
metacyclic group with `m = 2n`, `n = 2`, `r = 2n - 1`, and `t = n`, through `a^i ↦ a^i` and
`x a^i = a^{-i} x ↦ a^{-i} b` (`toMetacyclic`). The element `x` fixes the characters `ψ_y` of `⟨a⟩`
with `2y = 0`, which are `y = 0` and `y = n`, so `Dic_n` has `n + 3` classes, `4` linear characters,
and `n - 1` characters of degree `2`. -/

namespace Catalogue.DicyclicGroups

open OpenTanuki.RepresentationTheory QuaternionGroup

variable (n : ℕ) [NeZero n]

/-- The modulus `2n` is not zero. -/
instance neZeroTwoMul : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩

/-- The residue of `2n - 1` modulo `2n` is `-1`. -/
theorem cast_pred : ((2 * n - 1 : ℕ) : ZMod (2 * n)) = -1 := by
  rw [Nat.cast_sub (by have := NeZero.ne n; omega), ZMod.natCast_self, Nat.cast_one, zero_sub]

omit [NeZero n] in
/-- The residue `n` modulo `2n` is its own negative. -/
theorem neg_cast_self : -((n : ℕ) : ZMod (2 * n)) = n := by
  rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- The congruence `(2n - 1)^2 ≡ 1 (mod 2n)`. -/
instance factPow : Fact (((2 * n - 1 : ℕ) : ZMod (2 * n)) ^ 2 = 1) := ⟨by rw [cast_pred]; ring⟩

/-- The congruence `n (2n - 1) ≡ n (mod 2n)`. -/
instance factCarry : Fact (((n : ℕ) : ZMod (2 * n)) * ((2 * n - 1 : ℕ) : ZMod (2 * n)) =
    ((n : ℕ) : ZMod (2 * n))) :=
  ⟨by rw [cast_pred, mul_neg_one, neg_cast_self]⟩

/-- The isomorphism of `Dic_n` with the metacyclic group
`⟨a, b | a^{2n} = 1, b^2 = a^n, b a b⁻¹ = a^{2n-1}⟩`: the element `a^i` maps to `a^i` and
`x a^i = a^{-i} x` to `a^{-i} b`. -/
def toMetacyclic : DicyclicGroups n ≃* MetacyclicGroups (2 * n) 2 (2 * n - 1) n where
  toFun
    | a i => ⟨i, 0⟩
    | xa i => ⟨-i, 1⟩
  invFun y := if y.j = 0 then a y.i else xa (-y.i)
  left_inv := by rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> simp
  map_mul' := by
    rintro (u | u) (v | v) <;>
      simp only [a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa] <;>
      ext <;>
      simp [MetacyclicGroups.mul_i, MetacyclicGroups.mul_j, MetacyclicGroups.carry, cast_pred] <;>
      ring

/-- The element `x` fixes the two characters `ψ_y` of `⟨a⟩` with `2y = 0`. -/
theorem fixedCount_eq : MetacyclicGroups.fixedCount (2 * n) (2 * n - 1) = 2 := by
  rw [MetacyclicGroups.fixedCount_eq 2 (Or.inr (by rw [cast_pred]; norm_num))]
  exact Nat.gcd_eq_right (dvd_mul_right 2 n)

end Catalogue.DicyclicGroups

namespace Catalogue.DicyclicGroups

open OpenTanuki.RepresentationTheory

/-- Let `n ≥ 1`. Then the dicyclic group `Dic_n` of order `4n` has `n + 3` conjugacy classes, and
its irreducible complex characters are `4` of degree `1` and `n - 1` of degree `2`. -/
theorem characterData (n : ℕ) [NeZero n] :
    CharacterData (DicyclicGroups n) (n + 3)
      (Multiset.replicate 4 1 + Multiset.replicate (n - 1) 2) := by
  have h := MetacyclicGroups.characterData (m := 2 * n) (n := 2) (r := 2 * n - 1) (t := n)
    MetacyclicGroups.freeAction_two
  rw [fixedCount_eq] at h
  have hpos := NeZero.pos n
  have e1 : 2 * 2 + (2 * n - 2) / 2 = n + 3 := by omega
  have e2 : (2 * n - 2) / 2 = n - 1 := by omega
  rw [e1, e2] at h
  exact h.congr (toMetacyclic n).symm

end Catalogue.DicyclicGroups

namespace Catalogue.GeneralizedQuaternionGroups

open OpenTanuki.RepresentationTheory

/-- Let `n ≥ 3`. Then the generalized quaternion group `Q_{2^n}` of order `2^n` has `2^{n-2} + 3`
conjugacy classes, and its irreducible complex characters are `4` of degree `1` and `2^{n-2} - 1`
of degree `2`. The statement holds for the Lean group `Dic_{2^{n-2}}` at every `n`. -/
theorem characterData (n : ℕ) :
    CharacterData (GeneralizedQuaternionGroups n) (2 ^ (n - 2) + 3)
      (Multiset.replicate 4 1 + Multiset.replicate (2 ^ (n - 2) - 1) 2) :=
  DicyclicGroups.characterData (2 ^ (n - 2))

end Catalogue.GeneralizedQuaternionGroups
