import Catalogue.Properties.Support.Lie
import Catalogue.Support.LeibnizNilpotent

/-! Lemmas shared by the modular Lie algebras, those defined over a field of prime characteristic
with a basis indexed by vectors over a finite field.

* For `StructAlg R T` whose structure constants are graded by an abelian group `G`, so that
  `e_a e_b` is a multiple `W(g_a, g_b) e_c` of the basis element of degree `g_c = g_a + g_b` when
  there is one, the Jacobi identity reduces to an identity of the weights `W`
  (`StructAlg.leibniz_of_group_graded`).
* The base-`b` digits of the numbers below `b^len` are distinct for distinct numbers
  (`digitsVec_injective`), and every vector of digits arises (`exists_digitsVec_eq`). -/

namespace Catalogue

open OpenTanuki Finset Module Properties

namespace StructAlg

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-! ### Structure constants graded by an abelian group -/

/-- A sum over the basis indices of terms that vanish unless `g m = s`, for an injective `g`, is
the term at the index `m` with `g m = s` when there is one, and zero otherwise. -/
theorem sum_ite_eq_of_injective {G M : Type*} [AddCommMonoid M] [DecidableEq G] (g : Fin d → G)
    (hg : Function.Injective g) (s : G) (f : Fin d → M) :
    ∑ m, (if g m = s then f m else 0) =
      if h : ∃ m, g m = s then f h.choose else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single h.choose (fun b _ hb => ite_eq_right fun hgb =>
      hb (hg (hgb.trans h.choose_spec.symm))) (by simp)]
    exact ite_eq_left h.choose_spec
  · exact Finset.sum_eq_zero fun m _ => ite_eq_right fun hm => h ⟨m, hm⟩

/-- The Jacobi identity in Leibniz form for structure constants graded by an abelian group `G`:
when `g : Fin d → G` is injective and `T a b c = W(g_a, g_b)` for `g_c = g_a + g_b` and zero
otherwise, the identity holds when, for all basis elements of degrees `u`, `v`, `w` such that some
basis element has degree `u + v + w`, the weights satisfy
`W(v, w) W(u, v + w) = W(u, v) W(u + v, w) + W(u, w) W(v, u + w)`, each term taken as zero when no
basis element has the degree of its inner product. -/
theorem leibniz_of_group_graded {G : Type*} [AddCommGroup G] [DecidableEq G] (g : Fin d → G)
    (hg : Function.Injective g) (W : G → G → R)
    (hT : ∀ a b c, T a b c = if g c = g a + g b then W (g a) (g b) else 0)
    (hW : ∀ a b c l : Fin d, g l = g a + g b + g c →
      ((if ∃ m, g m = g b + g c then W (g b) (g c) * W (g a) (g b + g c) else 0) =
        (if ∃ m, g m = g a + g b then W (g a) (g b) * W (g a + g b) (g c) else 0) +
          (if ∃ m, g m = g a + g c then W (g a) (g c) * W (g b) (g a + g c) else 0)))
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) := by
  classical
  refine leibniz_of_tensor (fun i j k l => ?_) x y z
  -- each sum picks out the basis element of the degree of the inner product
  have e1 : ∑ m, T j k m * T i m l =
      if ∃ m, g m = g j + g k then
        W (g j) (g k) * (if g l = g i + (g j + g k) then W (g i) (g j + g k) else 0) else 0 := by
    have := sum_ite_eq_of_injective g hg (g j + g k)
      (fun m => W (g j) (g k) * (if g l = g i + g m then W (g i) (g m) else 0))
    simp only [hT]
    rw [show (∑ m, (if g m = g j + g k then W (g j) (g k) else 0) *
        (if g l = g i + g m then W (g i) (g m) else 0)) =
        ∑ m, (if g m = g j + g k then
          W (g j) (g k) * (if g l = g i + g m then W (g i) (g m) else 0) else 0) from
      Finset.sum_congr rfl fun m _ => by split_ifs <;> simp, this]
    by_cases h : ∃ m, g m = g j + g k
    · rw [dite_eq_left h, ite_eq_left h, h.choose_spec]
    · rw [dite_eq_right h, ite_eq_right h]
  have e2 : ∑ m, T i j m * T m k l =
      if ∃ m, g m = g i + g j then
        W (g i) (g j) * (if g l = g i + g j + g k then W (g i + g j) (g k) else 0) else 0 := by
    have := sum_ite_eq_of_injective g hg (g i + g j)
      (fun m => W (g i) (g j) * (if g l = g m + g k then W (g m) (g k) else 0))
    simp only [hT]
    rw [show (∑ m, (if g m = g i + g j then W (g i) (g j) else 0) *
        (if g l = g m + g k then W (g m) (g k) else 0)) =
        ∑ m, (if g m = g i + g j then
          W (g i) (g j) * (if g l = g m + g k then W (g m) (g k) else 0) else 0) from
      Finset.sum_congr rfl fun m _ => by split_ifs <;> simp, this]
    by_cases h : ∃ m, g m = g i + g j
    · rw [dite_eq_left h, ite_eq_left h, h.choose_spec]
    · rw [dite_eq_right h, ite_eq_right h]
  have e3 : ∑ m, T i k m * T j m l =
      if ∃ m, g m = g i + g k then
        W (g i) (g k) * (if g l = g j + (g i + g k) then W (g j) (g i + g k) else 0) else 0 := by
    have := sum_ite_eq_of_injective g hg (g i + g k)
      (fun m => W (g i) (g k) * (if g l = g j + g m then W (g j) (g m) else 0))
    simp only [hT]
    rw [show (∑ m, (if g m = g i + g k then W (g i) (g k) else 0) *
        (if g l = g j + g m then W (g j) (g m) else 0)) =
        ∑ m, (if g m = g i + g k then
          W (g i) (g k) * (if g l = g j + g m then W (g j) (g m) else 0) else 0) from
      Finset.sum_congr rfl fun m _ => by split_ifs <;> simp, this]
    by_cases h : ∃ m, g m = g i + g k
    · rw [dite_eq_left h, ite_eq_left h, h.choose_spec]
    · rw [dite_eq_right h, ite_eq_right h]
  rw [e1, e2, e3]
  by_cases hl : g l = g i + g j + g k
  · have h1 : g l = g i + (g j + g k) := by rw [hl, add_assoc]
    have h3 : g l = g j + (g i + g k) := by rw [hl]; abel
    rw [ite_eq_left h1, ite_eq_left hl, ite_eq_left h3]
    exact hW i j k l hl
  · have h1 : ¬ g l = g i + (g j + g k) := by rw [← add_assoc]; exact hl
    have h3 : ¬ g l = g j + (g i + g k) := by
      intro h; apply hl; rw [h]; abel
    rw [ite_eq_right h1, ite_eq_right hl, ite_eq_right h3]
    simp

end StructAlg

/-! ### Base-`b` digits -/

/-- The leading digit of `t < b^(len + 1)` is `t / b^len`. -/
theorem digitsVec_succ_zero {b len t : ℕ} (ht : t < b ^ (len + 1)) :
    digitsVec b (len + 1) t 0 = t / b ^ len := by
  simp only [digitsVec, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
  refine Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)
  rwa [← pow_succ]

/-- The digits of `t` after the leading one are the digits of `t % b^len`. -/
theorem digitsVec_succ_succ (b len t : ℕ) (j : Fin len) :
    digitsVec b (len + 1) t j.succ = digitsVec b len (t % b ^ len) j := by
  simp only [digitsVec, Fin.val_succ]
  have hj := j.2
  rw [show len + 1 - 1 - ((j : ℕ) + 1) = len - 1 - j by omega]
  set e := len - 1 - (j : ℕ)
  rw [show len = e + ((j : ℕ) + 1) by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self b (Nat.succ_ne_zero _))]

/-- A digit is smaller than the base. -/
theorem digitsVec_lt {b : ℕ} (hb : 0 < b) (len t : ℕ) (i : Fin len) : digitsVec b len t i < b :=
  Nat.mod_lt _ hb

/-- Numbers below `b^len` with the same `len` base-`b` digits are equal. -/
theorem digitsVec_injective {b : ℕ} (len : ℕ) {t t' : ℕ} (ht : t < b ^ len) (ht' : t' < b ^ len)
    (h : digitsVec b len t = digitsVec b len t') : t = t' := by
  induction len generalizing t t' with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at ht ht'; rw [ht, ht']
  | succ len ih =>
    have h0 := congrFun h 0
    rw [digitsVec_succ_zero ht, digitsVec_succ_zero ht'] at h0
    have hb : 0 < b ^ len := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb; simp at ht
      · exact pow_pos hb len
    have hr : t % b ^ len = t' % b ^ len :=
      ih (Nat.mod_lt _ hb) (Nat.mod_lt _ hb) (funext fun j => by
        rw [← digitsVec_succ_succ, ← digitsVec_succ_succ, h])
    rw [← Nat.div_add_mod t (b ^ len), ← Nat.div_add_mod t' (b ^ len), h0, hr]

/-- Every vector of `len` base-`b` digits is the vector of digits of a number below `b^len`. -/
theorem exists_digitsVec_eq {b : ℕ} (len : ℕ) (v : Fin len → ℕ) (hv : ∀ i, v i < b) :
    ∃ t < b ^ len, digitsVec b len t = v := by
  induction len with
  | zero => exact ⟨0, by simp, funext fun i => i.elim0⟩
  | succ len ih =>
    obtain ⟨r, hr, hrv⟩ := ih (fun j => v j.succ) (fun j => hv j.succ)
    have hlt : v 0 * b ^ len + r < b ^ (len + 1) := by
      have h0 := hv 0
      calc v 0 * b ^ len + r < v 0 * b ^ len + b ^ len := by omega
        _ = (v 0 + 1) * b ^ len := by ring
        _ ≤ b * b ^ len := Nat.mul_le_mul_right _ h0
        _ = b ^ (len + 1) := by ring
    refine ⟨v 0 * b ^ len + r, hlt, funext fun i => ?_⟩
    have hb : 0 < b ^ len := by
      rcases Nat.eq_zero_or_pos (b ^ len) with h | h
      · rw [h] at hr; omega
      · exact h
    cases i using Fin.cases with
    | zero =>
      rw [digitsVec_succ_zero hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt hr, zero_add]
    | succ j =>
      rw [digitsVec_succ_succ, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, hrv]

/-- Numbers below `b^len` whose digits have the same images in `ZMod b` are equal. -/
theorem cast_digitsVec_injective {b : ℕ} [NeZero b] (len : ℕ) {t t' : ℕ} (ht : t < b ^ len)
    (ht' : t' < b ^ len) (h : ∀ i, (digitsVec b len t i : ZMod b) = digitsVec b len t' i) :
    t = t' := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  refine digitsVec_injective len ht ht' (funext fun i => ?_)
  have := congrArg ZMod.val (h i)
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (digitsVec_lt hb len t i),
    Nat.mod_eq_of_lt (digitsVec_lt hb len t' i)] at this

/-- Every vector over `ZMod b` is the image of the digits of a number below `b^len`. -/
theorem exists_cast_digitsVec_eq {b : ℕ} [NeZero b] (len : ℕ) (y : Fin len → ZMod b) :
    ∃ t < b ^ len, ∀ i, (digitsVec b len t i : ZMod b) = y i := by
  obtain ⟨t, ht, hty⟩ := exists_digitsVec_eq len (fun i => (y i).val) (fun i => ZMod.val_lt (y i))
  exact ⟨t, ht, fun i => by rw [hty, ZMod.natCast_zmod_val]⟩

/-- A term `w z` that is kept only under a condition `P` is the term itself when `w` vanishes
whenever `P` fails, such as a weight `W(x, y)` kept only when some basis element has the degree
`x + y`. -/
theorem ite_mul_of_not {R : Type*} [MulZeroClass R] {P : Prop} [Decidable P] {w z : R}
    (h : ¬ P → w = 0) : (if P then w * z else 0) = w * z := by
  split_ifs with hn
  · rfl
  · rw [h hn, zero_mul]

end Catalogue
