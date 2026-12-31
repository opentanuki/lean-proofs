import Catalogue.Properties.BorelSubgroupsOverFiniteFields
import Mathlib.Algebra.CharP.CharAndCard

/-! The Borel subgroups `B_n(p)` over a prime field are supersolvable.

Give the position `(i, j)`, `i < j`, the key `κ(i, j) := (n - 1 - (j - i)) n + i`, so that positions
of larger height `j - i` have smaller keys. For `t ≤ n^2` let `N_t` be the set of unitriangular
matrices whose entries at the positions of key at least `t` vanish. A product `(gh)_{ij} =
∑_k g_{ik} h_{kj}` and a conjugate `(b g b^{-1})_{ij}` only involve entries of `g` at positions
`(k, l)` with `i ≤ k < l ≤ j`, whose keys are larger unless `(k, l) = (i, j)`; so each `N_t` is a
subgroup normal in `B_n(p)`, `N_0 = 1`, and `N_{n^2}` is the unitriangular group. The group
`N_{t+1}` is generated modulo `N_t` by `1 + e_{ab}` for the position `(a, b)` of key `t`, since every
element of `𝔽_p` is an integer. The quotient of `B_n(p)` by the unitriangular group is abelian
(diagonal entries multiply), hence supersolvable, which completes a chain of normal subgroups
with cyclic quotients. -/

namespace Catalogue.Properties.BorelSupersolvable

open Catalogue.Properties Catalogue.Properties.GroupFamilies Matrix
open Catalogue.BorelSubgroupsOverFiniteFields

variable {n : ℕ} {K : Type} [Field K]

/-- The key `κ(i, j) := (n - 1 - (j - i)) n + i` of a position. -/
def key (n : ℕ) (i j : Fin n) : ℕ := (n - 1 - (j.val - i.val)) * n + i.val

theorem key_lt_key {i j k l : Fin n} (h : l.val - k.val < j.val - i.val) : key n i j < key n k l := by
  unfold key
  have hj : j.val < n := j.isLt
  have hi : i.val < n := i.isLt
  have h1 : n - 1 - (j.val - i.val) + 1 ≤ n - 1 - (l.val - k.val) := by omega
  calc (n - 1 - (j.val - i.val)) * n + i.val < (n - 1 - (j.val - i.val)) * n + n := by omega
    _ = (n - 1 - (j.val - i.val) + 1) * n := by ring
    _ ≤ (n - 1 - (l.val - k.val)) * n := Nat.mul_le_mul_right n h1
    _ ≤ (n - 1 - (l.val - k.val)) * n + k.val := Nat.le_add_right _ _

theorem key_lt (i j : Fin n) : key n i j < n * n := by
  unfold key
  have hi : i.val < n := i.isLt
  calc (n - 1 - (j.val - i.val)) * n + i.val < (n - 1 - (j.val - i.val)) * n + n := by omega
    _ = (n - 1 - (j.val - i.val) + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n (by omega)

theorem key_inj {i j k l : Fin n} (hij : i < j) (hkl : k < l) (h : key n i j = key n k l) :
    i = k ∧ j = l := by
  unfold key at h
  have hi : i.val < n := i.isLt
  have hk : k.val < n := k.isLt
  have e1 := congrArg (· % n) h
  simp only [Nat.mul_add_mod_of_lt hi, Nat.mul_add_mod_of_lt hk] at e1
  have e2 : (n - 1 - (j.val - i.val)) * n = (n - 1 - (l.val - k.val)) * n := by omega
  have e3 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) e2
  have hij' : i.val < j.val := hij
  have hkl' : k.val < l.val := hkl
  have hj : j.val < n := j.isLt
  have hl : l.val < n := l.isLt
  exact ⟨Fin.ext e1, Fin.ext (by omega)⟩

/-- The entries of an element of `B_n(K)`. -/
abbrev ent (g : BorelSubgroupsOverFiniteFields n K) (i j : Fin n) : K := g.1.val i j

theorem ent_lower (g : BorelSubgroupsOverFiniteFields n K) {i j : Fin n} (h : j < i) : ent g i j = 0 :=
  (mem_iff n K g.1).1 g.2 h

theorem ent_mul (g h : BorelSubgroupsOverFiniteFields n K) (i j : Fin n) :
    ent (g * h) i j = ∑ k, ent g i k * ent h k j := by
  simp [ent, Matrix.mul_apply]

/-- Membership in `N_t`: unitriangular, with zero entries at the positions of key at least `t`. -/
def InN (t : ℕ) (g : BorelSubgroupsOverFiniteFields n K) : Prop :=
  (∀ i, ent g i i = 1) ∧ ∀ i j, i < j → t ≤ key n i j → ent g i j = 0

theorem inN_one (t : ℕ) : InN t (1 : BorelSubgroupsOverFiniteFields n K) :=
  ⟨fun i => by simp [ent], fun i j hij _ => by simp [ent, hij.ne]⟩

theorem inN_mul {t : ℕ} {g h : BorelSubgroupsOverFiniteFields n K} (hg : InN t g) (hh : InN t h) :
    InN t (g * h) := by
  refine ⟨fun i => by
    have h1 := hg.1 i
    have h2 := hh.1 i
    simp only [ent] at h1 h2 ⊢
    rw [diag_mul, h1, h2, one_mul], fun i j hij ht => ?_⟩
  rw [ent_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_trichotomy k i with hk | rfl | hk
  · rw [ent_lower g hk, zero_mul]
  · rw [hh.2 k j hij ht, mul_zero]
  · rcases lt_trichotomy k j with hkj | rfl | hkj
    · rw [hg.2 i k hk (ht.trans (key_lt_key (by
        have : i.val < k.val := hk
        have : k.val < j.val := hkj
        omega)).le), zero_mul]
    · rw [hg.2 i k hij ht, zero_mul]
    · rw [ent_lower h hkj, mul_zero]

theorem inN_pow {t : ℕ} {g : BorelSubgroupsOverFiniteFields n K} (hg : InN t g) (m : ℕ) :
    InN t (g ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact inN_one t
  | succ m ih => rw [pow_succ]; exact inN_mul ih hg

variable [Finite K]

instance : Finite (BorelSubgroupsOverFiniteFields n K) := Subtype.finite

/-- The subgroup `N_t`. -/
def N (t : ℕ) : Subgroup (BorelSubgroupsOverFiniteFields n K) where
  carrier := {g | InN t g}
  one_mem' := inN_one t
  mul_mem' := inN_mul
  inv_mem' := fun {g} hg => by
    have h := pow_orderOf_eq_one g
    have hpos := orderOf_pos g
    have : g⁻¹ = g ^ (orderOf g - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, h]
    show InN t g⁻¹
    rw [this]; exact inN_pow hg _

end Catalogue.Properties.BorelSupersolvable
