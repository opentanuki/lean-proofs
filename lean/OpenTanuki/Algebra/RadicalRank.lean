import OpenTanuki.Algebra.Structure
import OpenTanuki.Bilinear.Substitution
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-! Passing to a quotient by a nilpotent two-sided ideal removes at least twice the
dimension of the ideal from the multiplication rank. -/

namespace OpenTanuki

open Finset Module

variable (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]

/-- The rank of the multiplication in a quotient by a nilpotent two-sided ideal is at most
the algebra rank minus twice the dimension of the ideal. -/
theorem algebraRank_quotient_add_two_finrank_le (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    algebraRank F (A ⧸ I) + 2 * finrank F (I.restrictScalars F) ≤ algebraRank F A := by
  classical
  let r := algebraRank F A
  let J := I.restrictScalars F
  let q := Ideal.Quotient.mkₐ F I
  have hq (z : J) : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr z.2
  have hsurj : Function.Surjective q.toLinearMap := Ideal.Quotient.mkₐ_surjective F I
  obtain ⟨sectionMap, hsection⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hsec (x : A ⧸ I) : q (sectionMap x) = x := LinearMap.congr_fun hsection x
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum (LinearMap.mul F A)
  change ∀ x y, x * y = ∑ i : Fin r, (a i x * b i y) • c i at h
  obtain ⟨s, _, hs, es, hes⟩ := exists_eval_basis_in (univ : Finset (Fin r))
    (fun i => (a i).comp J.subtype) (by
      intro z hz
      apply Subtype.ext
      have hz' := h (z : A) 1
      have hs' : (∑ i : Fin r, (a i (z : A) * b i 1) • c i) = 0 :=
        sum_eq_zero fun i hi => by rw [show a i (z : A) = 0 from hz i hi, zero_mul, zero_smul]
      rwa [mul_one, hs'] at hz')
  obtain ⟨p, hp⟩ := exists_substitution_of_eval_basis J a es hes
  let u : A := 1 - (p 1 : A)
  have hu : IsUnit u := by
    obtain ⟨e, he⟩ := hI
    have hm : (p 1 : A) ^ e ∈ I ^ e := Ideal.pow_mem_pow (p 1).2 e
    rw [he] at hm
    have hn : IsNilpotent (p 1 : A) := ⟨e, Ideal.mem_bot.mp hm⟩
    exact hn.isUnit_one_sub
  obtain ⟨t, ht, htcard, et, het⟩ := exists_eval_basis_in sᶜ
    (fun i => (b i).comp J.subtype) (by
      intro z hz
      have he : u * (z : A) = 0 := by
        rw [h, sum_eq_zero]
        intro i _
        by_cases hi : i ∈ s
        · rw [show a i u = 0 from hp 1 ⟨i, hi⟩, zero_mul, zero_smul]
        · rw [show b i (z : A) = 0 from hz i (mem_compl.mpr hi), mul_zero, zero_smul]
      obtain ⟨v, hv⟩ := hu
      apply Subtype.ext
      have hzero := congrArg (fun w : A => (↑v⁻¹ : A) * w) he
      change (↑v⁻¹ : A) * (u * (z : A)) = (↑v⁻¹ : A) * 0 at hzero
      rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hzero)
  obtain ⟨p', hp'⟩ := exists_substitution_of_eval_basis J b et het
  let ι₁ : A ⧸ I →ₗ[F] A := sectionMap - J.subtype.comp (p.comp sectionMap)
  let ι₂ : A ⧸ I →ₗ[F] A := sectionMap - J.subtype.comp (p'.comp sectionMap)
  have hq₁ (x : A ⧸ I) : q (ι₁ x) = x := by
    change q (sectionMap x - (p (sectionMap x) : A)) = x
    rw [map_sub, hsec, hq, sub_zero]
  have hq₂ (x : A ⧸ I) : q (ι₂ x) = x := by
    change q (sectionMap x - (p' (sectionMap x) : A)) = x
    rw [map_sub, hsec, hq, sub_zero]
  let w := (s ∪ t)ᶜ
  have hkill (i : Fin r) (hi : i ∉ w) (x y : A ⧸ I) : a i (ι₁ x) * b i (ι₂ y) = 0 := by
    have hi' : i ∈ s ∪ t := Classical.byContradiction fun hni => hi (mem_compl.mpr hni)
    rcases mem_union.mp hi' with h | h
    · rw [show a i (ι₁ x) = 0 from hp (sectionMap x) ⟨i, h⟩, zero_mul]
    · rw [show b i (ι₂ y) = 0 from hp' (sectionMap y) ⟨i, h⟩, mul_zero]
  have hrank : algebraRank F (A ⧸ I) ≤ w.card := by
    apply bilinearRank_le_of_sum w (fun i => (a i).comp ι₁) (fun i => (b i).comp ι₂) (fun i => q (c i))
    intro x y
    calc
      x * y = q (ι₁ x * ι₂ y) := by rw [map_mul, hq₁, hq₂]
      _ = ∑ i : Fin r, (a i (ι₁ x) * b i (ι₂ y)) • q (c i) := by
        rw [h, map_sum]
        exact sum_congr rfl fun i _ => q.toLinearMap.map_smul _ _
      _ = ∑ i ∈ w, (a i (ι₁ x) * b i (ι₂ y)) • q (c i) := by
        symm
        exact sum_subset (subset_univ w) fun i _ hi => by rw [hkill i hi, zero_smul]
  have hst : Disjoint s t := disjoint_left.mpr fun _ hi hj => (mem_compl.mp (ht hj)) hi
  have hcard : w.card + (s.card + t.card) = r := by
    rw [← card_union_of_disjoint hst]
    simp only [w, card_compl_add_card, Fintype.card_fin]
  change algebraRank F (A ⧸ I) + 2 * finrank F J ≤ r
  omega

end OpenTanuki
