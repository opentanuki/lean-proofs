import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.AlternatingGroups
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Algebra.MaximalIdeals
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.Basic

namespace GroupAlgebras.R003512
open OpenTanuki Catalogue

/-- The elements of `A_4` in a fixed order: `v t^k` with `v` running through `1, (0 1)(2 3),
(0 2)(1 3), (0 3)(1 2)` and `t := (0 1 2)`. -/
def ofIdxP : Fin 12 → Equiv.Perm (Fin 4) :=
  let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let c : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  ![1, a, b, c, t, a * t, b * t, c * t, t * t, a * (t * t), b * (t * t), c * (t * t)]

theorem ofIdxP_sign : ∀ i, Equiv.Perm.sign (ofIdxP i) = 1 := by decide +kernel

theorem ofIdxP_mem (i : Fin 12) : ofIdxP i ∈ alternatingGroup (Fin 4) :=
  Equiv.Perm.mem_alternatingGroup.mpr (ofIdxP_sign i)

/-- The element of `A_4` at a position. -/
def ofIdx (i : Fin 12) : alternatingGroup (Fin 4) := ⟨ofIdxP i, ofIdxP_mem i⟩

/-- The position of an even permutation of `Fin 4` in that order. -/
def toIdxP (g : Equiv.Perm (Fin 4)) : Fin 12 :=
  if g = ofIdxP 0 then 0 else if g = ofIdxP 1 then 1 else if g = ofIdxP 2 then 2 else
  if g = ofIdxP 3 then 3 else if g = ofIdxP 4 then 4 else if g = ofIdxP 5 then 5 else
  if g = ofIdxP 6 then 6 else if g = ofIdxP 7 then 7 else if g = ofIdxP 8 then 8 else
  if g = ofIdxP 9 then 9 else if g = ofIdxP 10 then 10 else 11

theorem ofIdxP_toIdxP : ∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ofIdxP (toIdxP g) = g := by
  decide +kernel

theorem toIdxP_ofIdxP : ∀ i, toIdxP (ofIdxP i) = i := by decide +kernel

/-- A numbering of `A_4`. -/
def eA4 : alternatingGroup (Fin 4) ≃ Fin 12 where
  toFun g := toIdxP g.1
  invFun := ofIdx
  left_inv g := Subtype.ext (ofIdxP_toIdxP g.1 (Equiv.Perm.mem_alternatingGroup.mp g.2))
  right_inv := toIdxP_ofIdxP

/-- The product of the elements at positions `i` and `j` of `A_4`. -/
def mtL : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10], [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9], [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8], [4, 7, 5, 6, 8, 11, 9, 10, 0, 3, 1, 2], [5, 6, 4, 7, 9, 10, 8, 11, 1, 2, 0, 3], [6, 5, 7, 4, 10, 9, 11, 8, 2, 1, 3, 0], [7, 4, 6, 5, 11, 8, 10, 9, 3, 0, 2, 1], [8, 10, 11, 9, 0, 2, 3, 1, 4, 6, 7, 5], [9, 11, 10, 8, 1, 3, 2, 0, 5, 7, 6, 4], [10, 8, 9, 11, 2, 0, 1, 3, 6, 4, 5, 7], [11, 9, 8, 10, 3, 1, 0, 2, 7, 5, 4, 6]]

/-- The position of `g_i⁻¹ g_k` in `A_4`. -/
def ldL : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10], [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9], [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8], [8, 10, 11, 9, 0, 2, 3, 1, 4, 6, 7, 5], [10, 8, 9, 11, 2, 0, 1, 3, 6, 4, 5, 7], [11, 9, 8, 10, 3, 1, 0, 2, 7, 5, 4, 6], [9, 11, 10, 8, 1, 3, 2, 0, 5, 7, 6, 4], [4, 7, 5, 6, 8, 11, 9, 10, 0, 3, 1, 2], [7, 4, 6, 5, 11, 8, 10, 9, 3, 0, 2, 1], [5, 6, 4, 7, 9, 10, 8, 11, 1, 2, 0, 3], [6, 5, 7, 4, 10, 9, 11, 8, 2, 1, 3, 0]]

/-- The multiplication of `A_4` on positions. -/
def mt (i j : Fin 12) : Fin 12 := ⟨((mtL.getD i.val []).getD j.val 0) % 12, Nat.mod_lt _ (by decide)⟩

/-- Left division in `A_4` on positions. -/
def ld (i k : Fin 12) : Fin 12 := ⟨((ldL.getD i.val []).getD k.val 0) % 12, Nat.mod_lt _ (by decide)⟩

theorem mt_eq : ∀ i j : Fin 12, eA4 (eA4.symm i * eA4.symm j) = mt i j := by decide +kernel

theorem ld_mt : ∀ i j : Fin 12, ld i (mt i j) = j := by decide

theorem mt_ld : ∀ i k : Fin 12, mt i (ld i k) = k := by decide

/-- Left multiplication by the element at position `i` as a permutation of the positions. -/
def mtE (i : Fin 12) : Fin 12 ≃ Fin 12 where
  toFun := mt i
  invFun := ld i
  left_inv := ld_mt i
  right_inv := mt_ld i

/-- The group basis of `F[A_4]` in the numbering `eA4`. -/
noncomputable abbrev bA (R : Type) [Field R] :=
  Structures.MagmaAlgebra.basis R (alternatingGroup (Fin 4)) eA4

theorem bA_mul (R : Type) [Field R] (i j : Fin 12) : bA R i * bA R j = bA R (mt i j) := by
  rw [Structures.MagmaAlgebra.basis_mul_basis, mt_eq]

theorem bA_zero (R : Type) [Field R] : bA R 0 = 1 := by
  rw [Structures.MagmaAlgebra.basis_apply, MonoidAlgebra.one_def]
  congr 1

/-- The element `∑ v_i g_i` of `F[A_4]` for an integer vector `v`. -/
noncomputable def emb (R : Type) [Field R] (v : Fin 12 → ℤ) : MonoidAlgebra R (alternatingGroup (Fin 4)) :=
  ∑ i, (v i : R) • bA R i

/-- The coordinates of a product of two integer vectors. -/
def mulZ (v w : Fin 12 → ℤ) : Fin 12 → ℤ := fun k => ∑ i, v i * w (ld i k)

/-- The unit vector at a position. -/
def ev (g : Fin 12) : Fin 12 → ℤ := fun i => if i = g then 1 else 0

theorem emb_mul (R : Type) [Field R] (v w : Fin 12 → ℤ) :
    emb R v * emb R w = emb R (mulZ v w) := by
  simp only [emb, mulZ]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_smul_comm, bA_mul, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fintype.sum_equiv (mtE i) _ _ fun j => by simp only [mtE, Equiv.coe_fn_mk, ld_mt]

theorem emb_ev (R : Type) [Field R] (g : Fin 12) : emb R (ev g) = bA R g := by
  simp only [emb, ev]
  rw [Finset.sum_eq_single g]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ g) h

theorem emb_add (R : Type) [Field R] (v w : Fin 12 → ℤ) : emb R (v + w) = emb R v + emb R w := by
  simp only [emb, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem emb_sum (R : Type) [Field R] {S : ℕ} (u : Fin S → Fin 12 → ℤ) :
    emb R (fun k => ∑ s, u s k) = ∑ s, emb R (u s) := by
  simp only [emb, Int.cast_sum, Finset.sum_smul]
  exact Finset.sum_comm

theorem emb_congr (R : Type) [Field R] [CharP R 2] {v w : Fin 12 → ℤ} (h : ∀ i, v i % 2 = w i % 2) :
    emb R v = emb R w := by
  simp only [emb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(CharP.intCast_eq_intCast R 2).mpr (h i)]

theorem emb_lin (R : Type) [Field R] (g : Fin 12) (α β : Fin 12 → ℤ) :
    emb R (fun i => ev g i - (α g * ev 0 i + β g * ev 4 i)) =
      bA R g - ((α g : R) • bA R 0 + (β g : R) • bA R 4) := by
  rw [← emb_ev R g, ← emb_ev R 0, ← emb_ev R 4]
  simp only [emb, Int.cast_sub, Int.cast_add, Int.cast_mul, sub_smul, add_smul, mul_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]

theorem mem_even (R : Type) [Field R] [CharP R 2] (M : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (y : Fin 12 → ℤ) (h : ∀ k, y k % 2 = 0) : emb R y ∈ M := by
  have e : emb R y = emb R 0 := emb_congr R fun k => by rw [h k]; simp
  rw [e]
  simp only [emb, Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero]
  exact M.zero_mem

/-- An element congruent modulo `2` to `∑ p_s q_s` with every `q_s` in a two-sided ideal lies in it. -/
theorem mem_cert (R : Type) [Field R] [CharP R 2] (M : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    {S : ℕ} (p q : Fin S → Fin 12 → ℤ) (hq : ∀ s, emb R (q s) ∈ M) (y : Fin 12 → ℤ)
    (h : ∀ k, y k % 2 = (∑ s, mulZ (p s) (q s) k) % 2) : emb R y ∈ M := by
  rw [emb_congr R h, emb_sum R (fun s => mulZ (p s) (q s))]
  refine sum_mem fun s _ => ?_
  rw [← emb_mul]
  exact M.mul_mem_left _ _ (hq s)

theorem forall_of_basis (R : Type) [Field R] (M : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (z1 z2 : MonoidAlgebra R (alternatingGroup (Fin 4))) (h : ∀ g, z1 * bA R g * z2 ∈ M) :
    ∀ a, z1 * a * z2 ∈ M := by
  intro a
  rw [← (bA R).sum_repr a, Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, Algebra.smul_def]
  exact M.mul_mem_left _ _ (h g)

/-- A maximal two-sided ideal is prime: if `z_1 a z_2 ∈ M` for every `a`, then `z_1 ∈ M` or `z_2 ∈ M`. -/
theorem prime_of_coatom {A : Type*} [Ring A] {M : TwoSidedIdeal A} (hM : IsCoatom M) {z1 z2 : A}
    (h : ∀ a, z1 * a * z2 ∈ M) : z1 ∈ M ∨ z2 ∈ M := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.mp hc
  let N : TwoSidedIdeal A := TwoSidedIdeal.mk' {y | ∀ a, z1 * a * y ∈ M}
    (show ∀ a, z1 * a * 0 ∈ M from fun a => by rw [mul_zero]; exact M.zero_mem)
    (fun {x y} hx hy => show ∀ a, z1 * a * (x + y) ∈ M from fun a => by
      rw [mul_add]; exact M.add_mem (hx a) (hy a))
    (fun {x} hx => show ∀ a, z1 * a * (-x) ∈ M from fun a => by
      rw [mul_neg]; exact M.neg_mem (hx a))
    (fun {x y} hy => show ∀ a, z1 * a * (x * y) ∈ M from fun a => by
      simpa only [mul_assoc] using hy (a * x))
    (fun {x y} hx => show ∀ a, z1 * a * (x * y) ∈ M from fun a => by
      simpa only [mul_assoc] using M.mul_mem_right _ y (hx a))
  have hmem : ∀ y, y ∈ N ↔ ∀ a, z1 * a * y ∈ M := fun y => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  have hle : M ≤ N := fun y hy => (hmem y).mpr fun a => M.mul_mem_left _ _ hy
  have hlt : M < N := lt_of_le_of_ne hle fun e => h2 (by rw [e]; exact (hmem z2).mpr h)
  have htop := hM.2 N hlt
  have h1N : (1 : A) ∈ N := by rw [htop]; trivial
  have h1' := (hmem 1).mp h1N 1
  rw [mul_one, mul_one] at h1'
  exact h1 h1'

/-- The sum of the Klein four-group. -/
def vN : Fin 12 → ℤ := ev 0 + ev 1 + ev 2 + ev 3

/-- The elements `1 + v` for the involutions `v`. -/
def vX : Fin 3 → Fin 12 → ℤ := ![ev 0 + ev 1, ev 0 + ev 2, ev 0 + ev 3]

/-- The element `1 + t`. -/
def vZ1 : Fin 12 → ℤ := ev 0 + ev 4

/-- The element `1 + t + t^2`. -/
def vZ2 : Fin 12 → ℤ := ev 0 + ev 4 + ev 8

/-- `(1 + v) g (1 + v)` is `0` or `g N` modulo `2`. -/
def c2 (g : Fin 12) : ℤ := if g.val < 4 then 0 else 1

def c3L : List (List (List ℤ)) := [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]
def c3 (g : Fin 12) (s : Fin 3) (i : Fin 12) : ℤ := ((c3L.getD g.val []).getD s.val []).getD i.val 0

def cAL : List (List (List ℤ)) := [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]]
def cAc (g : Fin 12) (s : Fin 4) (i : Fin 12) : ℤ := ((cAL.getD g.val []).getD s.val []).getD i.val 0

def cBL : List (List (List ℤ)) := [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]
def cBc (g : Fin 12) (s : Fin 4) (i : Fin 12) : ℤ := ((cBL.getD g.val []).getD s.val []).getD i.val 0

/-- Coefficients of `1` and `t` in the image of `g` modulo `1 + v` and `1 + t + t^2`. -/
def αB : Fin 12 → ℤ := ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1]
def βB : Fin 12 → ℤ := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

def qA : Fin 4 → Fin 12 → ℤ := ![vX 0, vX 1, vX 2, vZ1]
def qB : Fin 4 → Fin 12 → ℤ := ![vX 0, vX 1, vX 2, vZ2]

theorem step1 : ∀ g k : Fin 12, mulZ (mulZ vN (ev g)) vN k % 2 = 0 := by decide +kernel

theorem step2 : ∀ (v : Fin 3) (g k : Fin 12), mulZ (mulZ (vX v) (ev g)) (vX v) k % 2 =
    (∑ _s : Fin 1, mulZ (fun i => c2 g * ev g i) vN k) % 2 := by decide +kernel

theorem step3 : ∀ g k : Fin 12, mulZ (mulZ vZ1 (ev g)) vZ2 k % 2 =
    (∑ s : Fin 3, mulZ (c3 g s) (vX s) k) % 2 := by decide +kernel

theorem stepA : ∀ g k : Fin 12, (ev g k - (1 * ev 0 k + 0 * ev 4 k)) % 2 =
    (∑ s : Fin 4, mulZ (cAc g s) (qA s) k) % 2 := by decide +kernel

theorem stepB : ∀ g k : Fin 12, (ev g k - (αB g * ev 0 k + βB g * ev 4 k)) % 2 =
    (∑ s : Fin 4, mulZ (cBc g s) (qB s) k) % 2 := by decide +kernel

/-- The norm `N` of the Klein four-group is central with `N^2 = 0`, so it lies in every maximal
two-sided ideal. -/
theorem memN (R : Type) [Field R] [CharP R 2] (M : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (hM : IsCoatom M) : emb R vN ∈ M := by
  have h : ∀ a, emb R vN * a * emb R vN ∈ M := forall_of_basis R M _ _ fun g => by
    rw [← emb_ev, emb_mul, emb_mul]
    exact mem_even R M _ (step1 g)
  exact (prime_of_coatom hM h).elim id id

/-- `(1 + v) g (1 + v)` is `0` or `g N`, so `1 + v` lies in every maximal two-sided ideal. -/
theorem memX (R : Type) [Field R] [CharP R 2] (M : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (hM : IsCoatom M) (v : Fin 3) : emb R (vX v) ∈ M := by
  have hN := memN R M hM
  have h : ∀ a, emb R (vX v) * a * emb R (vX v) ∈ M := forall_of_basis R M _ _ fun g => by
    rw [← emb_ev, emb_mul, emb_mul]
    exact mem_cert R M (fun _ : Fin 1 => fun i => c2 g * ev g i) (fun _ => vN) (fun _ => hN) _ (step2 v g)
  exact (prime_of_coatom hM h).elim id id

/-- Modulo the ideal of the `1 + v`, `(1 + t) g (1 + t + t^2) = g (t^3 - 1) = 0`. -/
theorem memZ (R : Type) [Field R] [CharP R 2] (M : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (hM : IsCoatom M) : emb R vZ1 ∈ M ∨ emb R vZ2 ∈ M := by
  have hX := memX R M hM
  refine prime_of_coatom hM (forall_of_basis R M _ _ fun g => ?_)
  rw [← emb_ev, emb_mul, emb_mul]
  exact mem_cert R M (c3 g) vX hX _ (step3 g)

theorem decomp (R : Type) [Field R] (I : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (α β : Fin 12 → ℤ) (hc : ∀ g, emb R (fun i => ev g i - (α g * ev 0 i + β g * ev 4 i)) ∈ I)
    (y : MonoidAlgebra R (alternatingGroup (Fin 4))) :
    y - ((∑ g, (bA R).repr y g * (α g : R)) • bA R 0 +
      (∑ g, (bA R).repr y g * (β g : R)) • bA R 4) ∈ I := by
  have key : ∀ c : Fin 12 → R, (∑ g, c g • bA R g) - ((∑ g, c g * (α g : R)) • bA R 0 +
      (∑ g, c g * (β g : R)) • bA R 4) =
      ∑ g, c g • (bA R g - ((α g : R) • bA R 0 + (β g : R) • bA R 4)) := by
    intro c
    simp only [smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_smul]
  have k := key ((bA R).repr y)
  rw [(bA R).sum_repr y] at k
  rw [k]
  refine sum_mem fun g _ => ?_
  rw [Algebra.smul_def, ← emb_lin R g α β]
  exact I.mul_mem_left _ _ (hc g)

/-- If `1 + t` lies in two maximal two-sided ideals, both are the augmentation ideal. -/
theorem le_caseA (R : Type) [Field R] [CharP R 2]
    (M M' : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (hM : IsCoatom M) (hM' : IsCoatom M') (h1 : emb R vZ1 ∈ M) (h1' : emb R vZ1 ∈ M') : M ≤ M' := by
  intro y hy
  have hcA : ∀ I : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))), IsCoatom I →
      emb R vZ1 ∈ I → y - ((∑ g, (bA R).repr y g * ((1 : ℤ) : R)) • bA R 0 +
        (∑ g, (bA R).repr y g * ((0 : ℤ) : R)) • bA R 4) ∈ I := by
    intro I hI hz
    have hX := memX R I hI
    have hq : ∀ s, emb R (qA s) ∈ I := by
      intro s
      fin_cases s
      exacts [hX 0, hX 1, hX 2, hz]
    exact decomp R I (fun _ => 1) (fun _ => 0) (fun g => mem_cert R I (cAc g) qA hq _ (stepA g)) y
  have hA := hcA M hM h1
  have hA' := hcA M' hM' h1'
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, Finset.sum_const_zero, zero_smul,
    add_zero] at hA hA'
  by_cases h0 : ∑ g, (bA R).repr y g = 0
  · rw [h0, zero_smul, sub_zero] at hA'
    exact hA'
  · exfalso
    have h2 : (∑ g, (bA R).repr y g) • bA R 0 ∈ M := by
      have h3 := M.sub_mem hy hA
      rwa [sub_sub_cancel] at h3
    have h3 := M.mul_mem_left (algebraMap R _ (∑ g, (bA R).repr y g)⁻¹) _ h2
    rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ h0, one_smul, bA_zero] at h3
    exact hM.1 ((TwoSidedIdeal.one_mem_iff M).mp h3)

/-- If `1 + t + t^2` lies in two maximal two-sided ideals that miss `1 + t`, they are equal: modulo
both, every element is `a + c t`, and `1`, `t`, `1 + t` are not in a proper ideal. -/
theorem le_caseB (R : Type) [Field R] [CharP R 2] (h01 : ∀ r : R, r = 0 ∨ r = 1)
    (M M' : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))))
    (hM : IsCoatom M) (hM' : IsCoatom M') (h1 : emb R vZ1 ∉ M) (h2 : emb R vZ2 ∈ M)
    (h2' : emb R vZ2 ∈ M') : M ≤ M' := by
  intro y hy
  have hcB : ∀ I : TwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))), IsCoatom I →
      emb R vZ2 ∈ I → y - ((∑ g, (bA R).repr y g * (αB g : R)) • bA R 0 +
        (∑ g, (bA R).repr y g * (βB g : R)) • bA R 4) ∈ I := by
    intro I hI hz
    have hX := memX R I hI
    have hq : ∀ s, emb R (qB s) ∈ I := by
      intro s
      fin_cases s
      exacts [hX 0, hX 1, hX 2, hz]
    exact decomp R I αB βB (fun g => mem_cert R I (cBc g) qB hq _ (stepB g)) y
  have hB := hcB M hM h2
  have hB' := hcB M' hM' h2'
  have hw : (∑ g, (bA R).repr y g * (αB g : R)) • bA R 0 +
      (∑ g, (bA R).repr y g * (βB g : R)) • bA R 4 ∈ M := by
    have h3 := M.sub_mem hy hB
    rwa [sub_sub_cancel] at h3
  have h14 : bA R 4 ∉ M := by
    intro h
    have h5 := M.mul_mem_right _ (bA R 8) h
    rw [bA_mul, show mt 4 8 = 0 from by decide, bA_zero] at h5
    exact hM.1 ((TwoSidedIdeal.one_mem_iff M).mp h5)
  have h10 : bA R 0 ∉ M := by
    intro h
    rw [bA_zero] at h
    exact hM.1 ((TwoSidedIdeal.one_mem_iff M).mp h)
  have hz1 : emb R vZ1 = bA R 0 + bA R 4 := by
    simp only [vZ1, emb_add, emb_ev]
  rcases h01 (∑ g, (bA R).repr y g * (αB g : R)) with ha | ha <;>
    rcases h01 (∑ g, (bA R).repr y g * (βB g : R)) with hc | hc <;> rw [ha, hc] at hw hB'
  · rwa [zero_smul, zero_smul, add_zero, sub_zero] at hB'
  · rw [zero_smul, one_smul, zero_add] at hw
    exact absurd hw h14
  · rw [zero_smul, one_smul, add_zero] at hw
    exact absurd hw h10
  · rw [one_smul, one_smul, ← hz1] at hw
    exact absurd hw h1

/-- Over the field with two elements, `F[A_4]` has at most two maximal two-sided ideals: each one
contains the elements `1 + v` for `v` in the Klein four-group, and then `1 + t` or `1 + t + t^2`,
which determines it. -/
theorem card_le (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4)))) ≤ 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : CharP R 2 := charP_of_card_eq_prime hcard
  have h01 : ∀ r : R, r = 0 ∨ r = 1 := by
    intro r
    have h := FiniteField.pow_card r
    rw [hcard] at h
    have h' : r * (r - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, h, sub_self]
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0)
  let f : MaximalTwoSidedIdeal (MonoidAlgebra R (alternatingGroup (Fin 4))) → Bool :=
    fun M => decide (emb R vZ1 ∈ M.1)
  have hf : Function.Injective f := by
    intro M M' h
    have hiff : emb R vZ1 ∈ M.1 ↔ emb R vZ1 ∈ M'.1 := by simpa [f] using h
    have hle : M.1 ≤ M'.1 := by
      by_cases hz : emb R vZ1 ∈ M.1
      · exact le_caseA R M.1 M'.1 M.2 M'.2 hz (hiff.mp hz)
      · have hz' : emb R vZ1 ∉ M'.1 := fun h => hz (hiff.mpr h)
        exact le_caseB R h01 M.1 M'.1 M.2 M'.2 hz ((memZ R M.1 M.2).resolve_left hz)
          ((memZ R M'.1 M'.2).resolve_left hz')
    rcases eq_or_lt_of_le hle with e | hlt
    · exact Subtype.ext e
    · exact absurd (M.2.2 _ hlt) M'.2.1
  calc Nat.card _ ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Alder-Strassen with at most two maximal two-sided ideals: `2 · 12 - 2 = 22`. -/
theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    22 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.groupAlgebraMultiplication (Catalogue.AlternatingGroups 4) R)) := by
  have h1 := multiplicativeComplexity_alderStrassen R (MonoidAlgebra R (alternatingGroup (Fin 4)))
  have h2 := card_le R hcard
  have h4 := finrank_monoidAlgebra R (alternatingGroup (Fin 4))
  have h5 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]; rfl
  show 22 ≤ OpenTanuki.StraightLine.multiplicativeComplexity
    (OpenTanuki.bilinearPolynomials (LinearMap.mul R (MonoidAlgebra R (alternatingGroup (Fin 4)))))
  omega

end GroupAlgebras.R003512