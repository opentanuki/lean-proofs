import Catalogue.VerlindeFusionAlgebrasA1
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Verlinde fusion algebras `V_k(sl_2)` of type `A1` that the record O000299
asserts, for every level `k` and every field `F`.

* `V_k(sl_2)` is commutative (`isCommutative`), since the fusion rule is symmetric in `i` and `j`.
* `V_k(sl_2)` is unital (`isUnital`), since the rule gives `V_0 V_j = V_j V_0 = V_j`.
* `V_k(sl_2)` is associative (`isAssociative`). The coefficient of `V_l` in `V_i V_j` is `1` exactly
  when `(i, j, l)` is admissible (`tensor_eq`): `i ≤ j + l`, `j ≤ i + l`, `l ≤ i + j`,
  `i + j + l ≤ 2k`, and `i + j + l` is even, a condition symmetric in `i`, `j`, `l`. So the
  coefficient of `V_l` in `(V_i V_j) V_c` counts the `m` with `(i, j, m)` and `(c, l, m)`
  admissible, which form the progression `L ≤ m ≤ H`, `m ≡ L (mod 2)`, with
  `L := max(|i - j|, |c - l|)` and `H := min(i + j, 2k - i - j, c + l, 2k - c - l)`
  (`adm_and_adm_iff`); in `V_i (V_j V_c)` it counts the analogous progression for the pairs
  `(j, c)` and `(i, l)`. Both progressions have the same length, since `H - L` is the minimum of
  sixteen differences that form the same set for both pairings (`hi_sub_lo`), so a shift matches
  them (`card_shift`). -/

namespace Catalogue.VerlindeFusionAlgebrasA1

open Finset Properties

/-- For every level `k` and every field `F`, the Verlinde fusion algebra `V_k(sl_2)` is
commutative. -/
theorem isCommutative (k : ℕ) (F : Type*) [Field F] :
    IsCommutative (VerlindeFusionAlgebrasA1 k F) :=
  StructAlg.isCommutative_iff_tensor.2 fun i j l => by
    simp only [tensor]
    rw [show ((i : ℤ) - j).natAbs = ((j : ℤ) - i).natAbs by rw [← Int.natAbs_neg, neg_sub],
      Nat.add_comm (i : ℕ) j, Nat.sub_right_comm (2 * k) (i : ℕ) j]

/-- For every level `k` and every field `F`, `V_k(sl_2)` is unital, with identity `V_0`. -/
theorem isUnital (k : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (VerlindeFusionAlgebrasA1 k F) := by
  refine StructAlg.isUnital_of_tensor 0 (fun j l => ?_) (fun i l => ?_)
  · have hj := j.2
    have hl := l.2
    simp only [tensor, Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast,
      zero_add, Nat.sub_zero, Fin.ext_iff]
    by_cases h : (j : ℕ) = l
    · rw [ite_eq_left ⟨h.le, by omega, by rw [h]; exact Even.add_self _⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (by omega)), ite_eq_right h]
  · have hi := i.2
    have hl := l.2
    simp only [tensor, Fin.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast, add_zero,
      Fin.ext_iff]
    by_cases h : (i : ℕ) = l
    · rw [ite_eq_left ⟨h.le, by omega, by rw [h]; exact Even.add_self _⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (by omega)), ite_eq_right h]

/-! ### Associativity -/

/-- The triple `(a, b, x)` is admissible at level `K`: `a ≤ b + x`, `b ≤ a + x`, `x ≤ a + b`,
`a + b + x ≤ 2K`, and `a + b + x` is even. -/
def Adm (K a b x : ℕ) : Prop :=
  a ≤ b + x ∧ b ≤ a + x ∧ x ≤ a + b ∧ a + b + x ≤ 2 * K ∧ (a + b + x) % 2 = 0

/-- Admissibility is decidable. -/
instance (K a b x : ℕ) : Decidable (Adm K a b x) := by
  unfold Adm; infer_instance

/-- Admissibility is invariant under a cyclic permutation. -/
theorem adm_rotate (K a b x : ℕ) : Adm K a b x ↔ Adm K b x a := by
  unfold Adm; omega

/-- Admissibility is invariant under exchanging the last two entries. -/
theorem adm_swap (K a b x : ℕ) : Adm K a b x ↔ Adm K a x b := by
  unfold Adm; omega

/-- The fusion coefficient of `V_x` in `V_a V_b` is `1` when `(a, b, x)` is admissible and `0`
otherwise. -/
theorem tensor_eq (K : ℕ) (F : Type*) [Field F] (a b x : Fin (K + 1)) :
    tensor K F a b x = if Adm K a b x then 1 else 0 := by
  have ha := a.2
  have hb := b.2
  unfold tensor Adm
  congr 1
  apply propext
  rw [Nat.even_iff]
  omega

/-- The low end `max(|a - b|, |c - d|)` of the common third entries of admissible triples with the
pairs `(a, b)` and `(c, d)`. -/
def lo (a b c d : ℕ) : ℤ := max (max ((a : ℤ) - b) ((b : ℤ) - a)) (max ((c : ℤ) - d) ((d : ℤ) - c))

/-- The high end `min(a + b, 2K - a - b, c + d, 2K - c - d)` of the common third entries of
admissible triples with the pairs `(a, b)` and `(c, d)`. -/
def hi (K a b c d : ℕ) : ℤ :=
  min (min ((a : ℤ) + b) (2 * K - a - b)) (min ((c : ℤ) + d) (2 * K - c - d))

/-- The `m` with `(a, b, m)` and `(c, d, m)` admissible are those with `a + b + c + d` even,
`L ≤ m ≤ H`, and `m ≡ L (mod 2)`, for `L := lo a b c d` and `H := hi K a b c d`. -/
theorem adm_and_adm_iff (a b c d K m : ℕ) :
    (Adm K a b m ∧ Adm K c d m) ↔ ((a + b + c + d) % 2 = 0 ∧ lo a b c d ≤ m ∧
      (m : ℤ) ≤ hi K a b c d ∧ ((m : ℤ) - lo a b c d) % 2 = 0) := by
  unfold Adm lo hi
  omega

/-- The length `H - L` of the progression for the pairs `(i, j)` and `(c, l)` equals that for the
pairs `(j, c)` and `(i, l)`: both are the minimum of the same sixteen differences. -/
theorem hi_sub_lo (K i j c l : ℕ) : hi K i j c l - lo i j c l = hi K j c i l - lo j c i l := by
  unfold hi lo
  simp only [← min_sub_sub_right, ← min_sub_sub_left]
  ring_nf
  ac_rfl

/-- Two progressions `L ≤ m ≤ H`, `m ≡ L (mod 2)`, of the same length inside `{0, …, K}` have the
same number of elements. -/
theorem card_shift (K : ℕ) (e₁ e₂ : Prop) [Decidable e₁] [Decidable e₂] (he : e₁ ↔ e₂)
    (L₁ H₁ L₂ H₂ : ℤ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hH₁ : H₁ ≤ K) (hH₂ : H₂ ≤ K)
    (h : H₁ - L₁ = H₂ - L₂) :
    (univ.filter fun m : Fin (K + 1) =>
        e₁ ∧ L₁ ≤ m ∧ (m : ℤ) ≤ H₁ ∧ ((m : ℤ) - L₁) % 2 = 0).card =
      (univ.filter fun m : Fin (K + 1) =>
        e₂ ∧ L₂ ≤ m ∧ (m : ℤ) ≤ H₂ ∧ ((m : ℤ) - L₂) % 2 = 0).card := by
  refine Finset.card_bij'
    (fun m hm => ⟨((m : ℤ) - L₁ + L₂).toNat, by
      simp only [mem_filter, mem_univ, true_and] at hm; omega⟩)
    (fun m hm => ⟨((m : ℤ) - L₂ + L₁).toNat, by
      simp only [mem_filter, mem_univ, true_and] at hm; omega⟩) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact ⟨he.1 hm.1, by omega⟩
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact ⟨he.2 hm.1, by omega⟩
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    ext
    simp only
    omega
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    ext
    simp only
    omega

/-- For every level `k` and every field `F`, `V_k(sl_2)` is associative. -/
theorem isAssociative (k : ℕ) (F : Type*) [Field F] :
    IsAssociative (VerlindeFusionAlgebrasA1 k F) :=
  StructAlg.isAssociative_iff_tensor.2 fun i j c l => by
    have hiK := i.2
    have hjK := j.2
    have hcK := c.2
    have hlK := l.2
    simp only [tensor_eq, ite_zero_mul_ite_zero, one_mul, Finset.sum_boole]
    congr 1
    conv_lhs => rw [Finset.filter_congr (q := fun m : Fin (k + 1) => (i + j + c + l : ℕ) % 2 = 0 ∧
        lo i j c l ≤ (m : ℕ) ∧ ((m : ℕ) : ℤ) ≤ hi k i j c l ∧ (((m : ℕ) : ℤ) - lo i j c l) % 2 = 0)
      fun m _ => by rw [adm_rotate k m c l]; exact adm_and_adm_iff i j c l k m]
    conv_rhs => rw [Finset.filter_congr (q := fun m : Fin (k + 1) => (j + c + i + l : ℕ) % 2 = 0 ∧
        lo j c i l ≤ (m : ℕ) ∧ ((m : ℕ) : ℤ) ≤ hi k j c i l ∧ (((m : ℕ) : ℤ) - lo j c i l) % 2 = 0)
      fun m _ => by rw [adm_swap k i m l]; exact adm_and_adm_iff j c i l k m]
    exact card_shift k _ _ (by omega) _ _ _ _ (by unfold lo; omega) (by unfold lo; omega)
      (by unfold hi; omega) (by unfold hi; omega) (hi_sub_lo k i j c l)

end Catalogue.VerlindeFusionAlgebrasA1
