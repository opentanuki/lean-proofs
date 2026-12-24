import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! O000714 (Metacyclic groups). For integers `m, n ≥ 1` and `r, t` with `r^n ≡ 1` and
`t(r - 1) ≡ 0 (mod m)`, the metacyclic group `⟨a, b | a^m = 1, b^n = a^t, b a b⁻¹ = a^r⟩` has the
elements `a^i b^j` with `i : ZMod m` and `0 ≤ j < n`, multiplied by
`a^i b^j · a^{i'} b^{j'} = a^{i + r^j i' + ε t} b^{j + j' - ε n}` with `ε := 1` when `j + j' ≥ n` and
`ε := 0` otherwise. In Lean an element is the pair `⟨i, j⟩`, and the two congruences are the
instance arguments `Fact ((r : ZMod m) ^ n = 1)` and `Fact ((t : ZMod m) * r = t)` of the group
structure. -/

namespace Catalogue

/-- The element `a^i b^j` of the metacyclic group with the parameters `m, n, r, t`, for `i : ZMod m`
and `j : Fin n`. -/
@[ext]
structure MetacyclicGroups (m n r t : ℕ) where
  /-- The exponent `i` of `a`, modulo `m`. -/
  i : ZMod m
  /-- The exponent `j` of `b`, with `0 ≤ j < n`. -/
  j : Fin n
  deriving DecidableEq

namespace MetacyclicGroups

variable {m n r t : ℕ}

/-- The carry `ε t` of a product `b^j b^{j'}`: `t` when `j + j' ≥ n` and `0` otherwise. -/
def carry (m n t : ℕ) (j j' : Fin n) : ZMod m := if n ≤ (j : ℕ) + j' then (t : ZMod m) else 0

/-- The product `a^i b^j · a^{i'} b^{j'} := a^{i + r^j i' + ε t} b^{j + j' - ε n}`. -/
instance [NeZero n] : Mul (MetacyclicGroups m n r t) :=
  ⟨fun x y => ⟨x.i + (r : ZMod m) ^ (x.j : ℕ) * y.i + carry m n t x.j y.j, x.j + y.j⟩⟩

/-- The identity `a^0 b^0`. -/
instance [NeZero n] : One (MetacyclicGroups m n r t) := ⟨⟨0, 0⟩⟩

/-- The inverse: `(a^i)⁻¹ = a^{-i}`, and `(a^i b^j)⁻¹ := a^{-r^{n-j}(i + t)} b^{n-j}` for `j ≠ 0`. -/
instance [NeZero n] : Inv (MetacyclicGroups m n r t) :=
  ⟨fun x => if h : x.j = 0 then ⟨-x.i, 0⟩ else
    ⟨-((r : ZMod m) ^ (n - (x.j : ℕ)) * (x.i + t)), ⟨n - x.j, by
      have := x.j.isLt
      have h' := Fin.val_ne_iff.mpr h
      simp only [Fin.val_zero] at h'
      omega⟩⟩⟩

/-- The exponent of `a` in a product. -/
theorem mul_i [NeZero n] (x y : MetacyclicGroups m n r t) :
    (x * y).i = x.i + (r : ZMod m) ^ (x.j : ℕ) * y.i + carry m n t x.j y.j := rfl

/-- The exponent of `b` in a product. -/
theorem mul_j [NeZero n] (x y : MetacyclicGroups m n r t) : (x * y).j = x.j + y.j := rfl

/-- The identity has the exponents `0` and `0`. -/
theorem one_def [NeZero n] : (1 : MetacyclicGroups m n r t) = ⟨0, 0⟩ := rfl

/-- `t r^k ≡ t (mod m)` when `t r ≡ t`. -/
theorem t_mul_pow (ht : (t : ZMod m) * r = t) (k : ℕ) : (t : ZMod m) * (r : ZMod m) ^ k = t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, ht]

/-- The carries of a triple product agree. -/
theorem carry_assoc [NeZero n] (a b c : Fin n) :
    carry m n t a b + carry m n t (a + b) c = carry m n t b c + carry m n t a (b + c) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold carry
  rw [Fin.val_add_eq_ite a b, Fin.val_add_eq_ite b c]
  split_ifs <;> first | omega | ring

theorem pow_mul_carry (ht : (t : ZMod m) * r = t) [NeZero n] (k : ℕ) (b c : Fin n) :
    (r : ZMod m) ^ k * carry m n t b c = carry m n t b c := by
  unfold carry
  split_ifs
  · rw [mul_comm]; exact t_mul_pow ht k
  · simp

/-- The metacyclic group is a group when `r^n ≡ 1` and `t r ≡ t (mod m)`. -/
instance instGroup [NeZero n] [hr : Fact ((r : ZMod m) ^ n = 1)] [ht : Fact ((t : ZMod m) * r = t)] :
    Group (MetacyclicGroups m n r t) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext
      · have hxy : (r : ZMod m) ^ ((x.j + y.j : Fin n) : ℕ) =
            (r : ZMod m) ^ (x.j : ℕ) * (r : ZMod m) ^ (y.j : ℕ) := by
          rw [Fin.val_add, ← pow_eq_pow_mod _ hr.out, pow_add]
        simp only [mul_i, mul_j]
        rw [hxy]
        have key := carry_assoc (m := m) (t := t) x.j y.j z.j
        have hc := pow_mul_carry ht.out (x.j : ℕ) y.j z.j
        linear_combination key - hc
      · simp only [mul_j, add_assoc])
    (fun x => by
      have hx := x.j.isLt
      ext
      · simp [mul_i, one_def, carry, show ¬ (n ≤ (x.j : ℕ)) by omega]
      · simp [mul_j, one_def])
    (fun x => by
      have hx := x.j.isLt
      by_cases h : x.j = 0
      · have hinv : x⁻¹ = ⟨-x.i, 0⟩ := by
          show (if h : x.j = 0 then _ else _) = _
          simp [h]
        rw [hinv]
        ext
        · simp [mul_i, carry, one_def]
        · simp [mul_j, h, one_def]
      · have hj := Fin.val_ne_iff.mpr h
        simp only [Fin.val_zero] at hj
        have hinv : x⁻¹ = ⟨-((r : ZMod m) ^ (n - (x.j : ℕ)) * (x.i + t)),
            ⟨n - x.j, by omega⟩⟩ := by
          show (if h : x.j = 0 then _ else _) = _
          simp [h]
        rw [hinv]
        ext
        · simp only [mul_i, one_def, carry]
          simp only [show n ≤ n - (x.j : ℕ) + x.j by omega, ite_true]
          have := t_mul_pow ht.out (n - (x.j : ℕ))
          linear_combination -this
        · simp only [mul_j, one_def]
          simp only [Fin.val_add, Fin.val_zero]
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self])

/-- The metacyclic group is finite, with the `mn` pairs `(i, j)` as its elements. -/
def equivProd : MetacyclicGroups m n r t ≃ ZMod m × Fin n where
  toFun x := (x.i, x.j)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero m] : Fintype (MetacyclicGroups m n r t) := Fintype.ofEquiv _ equivProd.symm

end MetacyclicGroups

end Catalogue
