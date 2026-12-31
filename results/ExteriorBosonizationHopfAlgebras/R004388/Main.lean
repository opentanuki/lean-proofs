import Mathlib.Basic.Complex.Basic
import Catalogue.ExteriorBosonizationHopfAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Data.Nat.Bitwise

namespace ExteriorBosonizationHopfAlgebras.R004388
open OpenTanuki Catalogue

/-- The number of pairs of disjoint subsets of an `n`-set, as bit masks, is `3^n`. -/
theorem disj_count : ∀ n : ℕ, ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
    (fun p : ℕ × ℕ => p.1 &&& p.2 = 0)).card = 3 ^ n
  | 0 => by decide
  | n + 1 => by
    let A : Finset (Bool × Bool) := Finset.univ.filter fun q => ¬ (q.1 = true ∧ q.2 = true)
    have hA : A.card = 3 := by decide
    have himg : ((Finset.range (2 ^ (n + 1)) ×ˢ Finset.range (2 ^ (n + 1))).filter
        (fun p : ℕ × ℕ => p.1 &&& p.2 = 0)) =
        (A ×ˢ ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
          (fun p : ℕ × ℕ => p.1 &&& p.2 = 0))).image
          (fun x => (Nat.bit x.1.1 x.2.1, Nat.bit x.1.2 x.2.2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.exists, Prod.mk.injEq, A, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        refine ⟨decide (x % 2 = 1), decide (y % 2 = 1), x >>> 1, y >>> 1, ⟨?_, ⟨?_, ?_⟩, ?_⟩,
          Nat.bit_decide_mod_two_eq_one_shiftRight_one x, Nat.bit_decide_mod_two_eq_one_shiftRight_one y⟩
        · rw [← Nat.bit_decide_mod_two_eq_one_shiftRight_one x,
            ← Nat.bit_decide_mod_two_eq_one_shiftRight_one y, Nat.land_bit,
            Nat.bit_eq_zero_iff] at hxy
          intro h
          rw [h.1, h.2] at hxy
          simp at hxy
        · rw [← Nat.bit_lt_two_pow_succ_iff (b := decide (x % 2 = 1)),
            Nat.bit_decide_mod_two_eq_one_shiftRight_one]
          exact hx
        · rw [← Nat.bit_lt_two_pow_succ_iff (b := decide (y % 2 = 1)),
            Nat.bit_decide_mod_two_eq_one_shiftRight_one]
          exact hy
        · rw [← Nat.bit_decide_mod_two_eq_one_shiftRight_one x,
            ← Nat.bit_decide_mod_two_eq_one_shiftRight_one y, Nat.land_bit,
            Nat.bit_eq_zero_iff] at hxy
          exact hxy.1
      · rintro ⟨i, j, I, J, ⟨hij, ⟨hI, hJ⟩, hIJ⟩, rfl, rfl⟩
        refine ⟨⟨Nat.bit_lt_two_pow_succ_iff.mpr hI, Nat.bit_lt_two_pow_succ_iff.mpr hJ⟩, ?_⟩
        rw [Nat.land_bit, hIJ, Nat.bit_eq_zero_iff]
        refine ⟨rfl, ?_⟩
        cases i <;> cases j <;> simp_all
    rw [himg, Finset.card_image_of_injective, Finset.card_product, hA, disj_count n, pow_succ]
    · ring
    · rintro ⟨⟨i, j⟩, ⟨I, J⟩⟩ ⟨⟨i', j'⟩, ⟨I', J'⟩⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [Nat.bit_val, Nat.bit_val] at h1 h2
      cases i <;> cases i' <;> cases j <;> cases j' <;>
        simp only [Bool.toNat_true, Bool.toNat_false, Prod.mk.injEq, true_and, and_true,
          Bool.true_eq_false, Bool.false_eq_true, false_and, and_false] at h1 h2 ⊢ <;> omega

/-- The same count over `Fin (2^n)`. -/
theorem disj_count_fin (n : ℕ) :
    (Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) => (p.1 : ℕ) &&& p.2 = 0).card =
      3 ^ n := by
  rw [← disj_count n, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_product]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (2 ^ n), if i &&& (j : ℕ) = 0 then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun j => if i &&& j = 0 then 1 else 0) _

/-- The sign pattern of `E(n)`: the products of basis elements are `±` basis elements. -/
def ebSigns (n : ℕ) (a b w : Fin (2 ^ (n + 1))) : Option Bool :=
  if ((ExteriorBosonizationHopfAlgebras.indexEquiv n a).2 : ℕ) &&&
        (ExteriorBosonizationHopfAlgebras.indexEquiv n b).2 = 0 ∧
      ((ExteriorBosonizationHopfAlgebras.indexEquiv n a).2 : ℕ) ^^^
        (ExteriorBosonizationHopfAlgebras.indexEquiv n b).2 =
        (ExteriorBosonizationHopfAlgebras.indexEquiv n w).2 ∧
      (((ExteriorBosonizationHopfAlgebras.indexEquiv n a).1 : ℕ) +
        (ExteriorBosonizationHopfAlgebras.indexEquiv n b).1) % 2 =
        (ExteriorBosonizationHopfAlgebras.indexEquiv n w).1 then
    some (decide (Odd (((ExteriorBosonizationHopfAlgebras.indexEquiv n b).1 : ℕ) *
      ExteriorBosonizationHopfAlgebras.card n (ExteriorBosonizationHopfAlgebras.indexEquiv n a).2 +
      (Finset.univ.filter fun st : Fin n × Fin n => st.2 < st.1 ∧
        ((ExteriorBosonizationHopfAlgebras.indexEquiv n a).2 : ℕ).testBit st.1 ∧
        ((ExteriorBosonizationHopfAlgebras.indexEquiv n b).2 : ℕ).testBit st.2).card)))
  else none

theorem eb_eq (n : ℕ) : ExteriorBosonizationHopfAlgebras.tensor n ℂ = Tensor.ofSigns (ebSigns n) := by
  funext a b w
  simp only [ExteriorBosonizationHopfAlgebras.tensor, HopfQuiverLocal.numbered,
    HopfQuiverLocal.relTensor, ExteriorBosonizationHopfAlgebras.sign, Tensor.ofSigns, ebSigns]
  split_ifs with h
  · rw [← pow_add]
    generalize (((ExteriorBosonizationHopfAlgebras.indexEquiv n b).1 : ℕ) *
      ExteriorBosonizationHopfAlgebras.card n (ExteriorBosonizationHopfAlgebras.indexEquiv n a).2 +
      (Finset.univ.filter fun st : Fin n × Fin n => st.2 < st.1 ∧
        ((ExteriorBosonizationHopfAlgebras.indexEquiv n a).2 : ℕ).testBit st.1 ∧
        ((ExteriorBosonizationHopfAlgebras.indexEquiv n b).2 : ℕ).testBit st.2).card) = k
    by_cases ho : Odd k
    · simp [ho, ho.neg_one_pow]
    · have he : Even k := Nat.not_odd_iff_even.mp ho
      simp [ho, he.neg_one_pow]
  · rfl

theorem eb_mem (n : ℕ) (w : Fin (2 ^ (n + 1))) (q : Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1))) :
    q ∈ signSupport (ebSigns n) w ↔
      (((ExteriorBosonizationHopfAlgebras.indexEquiv n q.1).2 : ℕ) &&&
          (ExteriorBosonizationHopfAlgebras.indexEquiv n q.2).2 = 0 ∧
        ExteriorBosonizationHopfAlgebras.indexEquiv n w =
          (⟨(((ExteriorBosonizationHopfAlgebras.indexEquiv n q.1).1 : ℕ) +
              (ExteriorBosonizationHopfAlgebras.indexEquiv n q.2).1) % 2, Nat.mod_lt _ (by norm_num)⟩,
           ⟨((ExteriorBosonizationHopfAlgebras.indexEquiv n q.1).2 : ℕ) ^^^
              (ExteriorBosonizationHopfAlgebras.indexEquiv n q.2).2,
            Nat.xor_lt_two_pow (ExteriorBosonizationHopfAlgebras.indexEquiv n q.1).2.isLt
              (ExteriorBosonizationHopfAlgebras.indexEquiv n q.2).2.isLt⟩)) := by
  unfold signSupport
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ebSigns, Prod.ext_iff, Fin.ext_iff]
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    exact ⟨h.1, h.2.2.symm, h.2.1.symm⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.2.symm, h'.2.1.symm⟩

theorem eb_cost (n : ℕ) : signCost (ebSigns n) ≤ 8 * 3 ^ n - 2 ^ (n + 1) := by
  classical
  set e := ExteriorBosonizationHopfAlgebras.indexEquiv n with he
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  -- every output has a term
  have hpos : ∀ w, 1 ≤ (signSupport (ebSigns n) w).card := by
    intro w
    refine Finset.card_pos.mpr ⟨(e.symm (0, ⟨0, hP⟩), w), ?_⟩
    rw [eb_mem]
    simp only [← he, Equiv.apply_symm_apply, Fin.val_zero, Nat.zero_and, Nat.zero_xor, zero_add,
      true_and]
    exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt (e w).1.isLt).symm) (Fin.ext rfl)
  -- double counting
  have hsum : ∑ w, (signSupport (ebSigns n) w).card = 4 * 3 ^ n := by
    have h1 : ∑ w, (signSupport (ebSigns n) w).card =
        ∑ q : Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1)),
          (if ((e q.1).2 : ℕ) &&& (e q.2).2 = 0 then 1 else 0) := by
      simp only [Finset.card_eq_sum_ones]
      rw [show (∑ w, ∑ q ∈ signSupport (ebSigns n) w, (1 : ℕ)) =
          ∑ w, ∑ q, (if q ∈ signSupport (ebSigns n) w then 1 else 0) from
        Finset.sum_congr rfl fun w _ => by rw [← Finset.sum_filter]; congr 1; ext q; simp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [eb_mem, ← he]
      by_cases hd : ((e q.1).2 : ℕ) &&& (e q.2).2 = 0
      · simp only [hd, true_and, ite_true, ← Equiv.eq_symm_apply]
        rw [Finset.sum_ite_eq']
        simp
      · simp [hd]
    have h2 : ∑ q : Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1)),
        (if ((e q.1).2 : ℕ) &&& (e q.2).2 = 0 then 1 else 0) =
        ∑ u : Fin 2 × Fin (2 ^ n), ∑ v : Fin 2 × Fin (2 ^ n),
          (if (u.2 : ℕ) &&& v.2 = 0 then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun a _ =>
        Equiv.sum_comp e (fun v => if ((e a).2 : ℕ) &&& v.2 = 0 then 1 else 0)]
      exact Equiv.sum_comp e (fun u => ∑ v : Fin 2 × Fin (2 ^ n),
        if (u.2 : ℕ) &&& v.2 = 0 then 1 else 0)
    have h3 : ∑ u : Fin 2 × Fin (2 ^ n), ∑ v : Fin 2 × Fin (2 ^ n),
        (if (u.2 : ℕ) &&& v.2 = 0 then 1 else 0) = 4 * 3 ^ n := by
      have h4 := disj_count_fin n
      rw [Finset.card_filter, Fintype.sum_prod_type] at h4
      have hpair : ∀ g : Fin (2 ^ n) → ℕ, ∑ v : Fin 2 × Fin (2 ^ n), g v.2 = 2 * ∑ v2, g v2 := by
        intro g
        rw [Fintype.sum_prod_type]
        simp
      rw [Finset.sum_congr rfl fun u _ => hpair (fun v2 => if (u.2 : ℕ) &&& v2 = 0 then 1 else 0)]
      rw [hpair (fun u2 => 2 * ∑ v2 : Fin (2 ^ n), if (u2 : ℕ) &&& v2 = 0 then 1 else 0),
        ← Finset.mul_sum]
      simp only at h4
      rw [h4]
      ring
    rw [h1, h2, h3]
  have h5 : ∑ w, (2 * (signSupport (ebSigns n) w).card - 1) + ∑ _w : Fin (2 ^ (n + 1)), 1 =
      2 * ∑ w, (signSupport (ebSigns n) w).card := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by have := hpos w; omega
  have h6 : ∑ _w : Fin (2 ^ (n + 1)), (1 : ℕ) = 2 ^ (n + 1) := by simp
  unfold signCost
  omega

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.ExteriorBosonizationHopfAlgebras.basis n ℂ) (Catalogue.ExteriorBosonizationHopfAlgebras.basis n ℂ) (Catalogue.ExteriorBosonizationHopfAlgebras.basis n ℂ) (Catalogue.exteriorBosonizationMultiplication n ℂ)) ≤ (8 * 3 ^ n - 2 ^ (n + 1)) := by
  have _hn := h_n
  rw [Catalogue.exteriorBosonizationMultiplication, ExteriorBosonizationHopfAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis, eb_eq]
  refine totalComplexity_ofSigns_le _ (fun w _ =>
    ⟨((ExteriorBosonizationHopfAlgebras.indexEquiv n).symm (0, ⟨0, Nat.two_pow_pos n⟩), w), ?_⟩)
    _ (eb_cost n)
  have hw := ((ExteriorBosonizationHopfAlgebras.indexEquiv n) w).1.isLt
  simp only [ebSigns, Equiv.apply_symm_apply, Fin.val_zero, Nat.zero_and, Nat.zero_xor, zero_add,
    Nat.mod_eq_of_lt hw, and_self, ExteriorBosonizationHopfAlgebras.card, Nat.zero_testBit,
    Bool.false_eq_true, false_and, and_false, Finset.filter_false, Finset.card_empty, mul_zero,
    ↓reduceIte]
  decide

end ExteriorBosonizationHopfAlgebras.R004388