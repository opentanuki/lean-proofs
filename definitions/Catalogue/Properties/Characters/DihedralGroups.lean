import Catalogue.DihedralGroups
import Catalogue.Properties.Characters.MetacyclicGroups

/-! The complex characters of the dihedral groups `D_n` of order `2n` of record O000705. The group
`D_n` is the metacyclic group with `m = n`, `n = 2`, `r = n - 1`, and `t = 0`, through
`r^a ↦ a^a` and `s r^a = r^{-a} s ↦ a^{-a} b` (`toMetacyclic`). The reflection `s` fixes the
characters `ψ_x` of the rotations with `2x = 0`, which number `gcd(n, 2)`, so for odd `n` the group
has `(n + 3)/2` classes, `2` linear characters, and `(n - 1)/2` characters of degree `2`, and for
even `n` it has `(n + 6)/2` classes, `4` linear characters, and `(n - 2)/2` characters of
degree `2`. -/

namespace Catalogue.DihedralGroups

open OpenTanuki.RepresentationTheory DihedralGroup

variable (n : ℕ) [NeZero n]

/-- The residue of `n - 1` modulo `n` is `-1`. -/
theorem cast_pred : ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), ZMod.natCast_self, Nat.cast_one,
    zero_sub]

/-- The congruence `(n - 1)^2 ≡ 1 (mod n)`. -/
instance factPow : Fact (((n - 1 : ℕ) : ZMod n) ^ 2 = 1) := ⟨by rw [cast_pred]; ring⟩

/-- The congruence `0 · (n - 1) ≡ 0 (mod n)`. -/
instance factZero : Fact (((0 : ℕ) : ZMod n) * ((n - 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n)) :=
  ⟨by simp⟩

/-- The isomorphism of `D_n` with the metacyclic group `⟨a, b | a^n = b^2 = 1, b a b⁻¹ = a^{n-1}⟩`:
the rotation `r^i` maps to `a^i` and the reflection `s r^i = r^{-i} s` to `a^{-i} b`. -/
def toMetacyclic : DihedralGroups n ≃* MetacyclicGroups n 2 (n - 1) 0 where
  toFun
    | r i => ⟨i, 0⟩
    | sr i => ⟨-i, 1⟩
  invFun x := if x.j = 0 then r x.i else sr (-x.i)
  left_inv := by rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> simp
  map_mul' := by
    rintro (a | a) (b | b) <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
      ext <;>
      simp [MetacyclicGroups.mul_i, MetacyclicGroups.mul_j, MetacyclicGroups.carry, cast_pred] <;>
      ring

/-- The reflection fixes the characters `ψ_x` of the rotations with `2x = 0`, and there are
`gcd(n, 2)` of them. -/
theorem fixedCount_eq : MetacyclicGroups.fixedCount n (n - 1) = Nat.gcd n 2 := by
  refine MetacyclicGroups.fixedCount_eq 2 (Or.inr ?_)
  rw [cast_pred]
  norm_num

/-- Let `n ≥ 1`. Then `D_n` has `2g + (n - g)/2` conjugacy classes, with `g := gcd(n, 2)`, and its
character degrees are `1`, `2g` times, and `2`, `(n - g)/2` times. -/
theorem characterData_gcd :
    CharacterData (DihedralGroups n) (Nat.gcd n 2 * 2 + (n - Nat.gcd n 2) / 2)
      (Multiset.replicate (Nat.gcd n 2 * 2) 1 + Multiset.replicate ((n - Nat.gcd n 2) / 2) 2) := by
  have h := MetacyclicGroups.characterData (m := n) (n := 2) (r := n - 1) (t := 0)
    MetacyclicGroups.freeAction_two
  rw [fixedCount_eq] at h
  exact h.congr (toMetacyclic n).symm

end Catalogue.DihedralGroups

namespace Catalogue.DihedralGroups

open OpenTanuki.RepresentationTheory

/-- Let `n` be odd. Then the dihedral group `D_n` of order `2n` has `(n + 3)/2` conjugacy classes,
and its irreducible complex characters are `2` of degree `1` and `(n - 1)/2` of degree `2`. -/
theorem characterData_of_odd (n : ℕ) (hn : Odd n) :
    CharacterData (DihedralGroups n) ((n + 3) / 2)
      (Multiset.replicate 2 1 + Multiset.replicate ((n - 1) / 2) 2) := by
  have : NeZero n := ⟨fun h => by simp [h] at hn⟩
  have hg : Nat.gcd n 2 = 1 := Nat.coprime_two_right.mpr hn
  have h := characterData_gcd n
  rw [hg] at h
  obtain ⟨a, rfl⟩ := hn
  have e1 : 1 * 2 + (2 * a + 1 - 1) / 2 = (2 * a + 1 + 3) / 2 := by omega
  rw [e1] at h
  simpa using h

/-- Let `n ≥ 2` be even. Then the dihedral group `D_n` of order `2n` has `(n + 6)/2` conjugacy
classes, and its irreducible complex characters are `4` of degree `1` and `(n - 2)/2` of
degree `2`. -/
theorem characterData_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    CharacterData (DihedralGroups n) ((n + 6) / 2)
      (Multiset.replicate 4 1 + Multiset.replicate ((n - 2) / 2) 2) := by
  have hg : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp hn)
  have h := characterData_gcd n
  rw [hg] at h
  have hpos := NeZero.pos n
  obtain ⟨a, rfl⟩ := hn
  have e1 : 2 * 2 + (a + a - 2) / 2 = (a + a + 6) / 2 := by omega
  rw [e1] at h
  simpa using h

end Catalogue.DihedralGroups
