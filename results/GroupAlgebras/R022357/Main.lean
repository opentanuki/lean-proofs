import Catalogue.GroupAlgebras
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.FieldTheory.Finite.Basic

namespace GroupAlgebras.R022357
open OpenTanuki Catalogue
open Module

/-- The extraspecial group `(a, b, c)` of order `p^{2m+1}` and exponent `p` has at most
`p^{2m} - 1 + p` conjugacy classes: the central elements `(0, 0, c)` are singletons, and every
other class is determined by `(a, b)`, because conjugation shifts `c` by `∑ (a'_i b_i - a_i b'_i)`,
which takes every value. -/
theorem card_conjClasses_extraspecial_le (p m : ℕ) [Fact p.Prime] :
    Nat.card (ConjClasses (ExtraspecialGroup p m)) ≤ p ^ (2 * m) - 1 + p := by
  classical
  let f : ExtraspecialGroup p m → ((Fin m → ZMod p) × (Fin m → ZMod p)) × ZMod p :=
    fun g => ((g.a, g.b), if (g.a, g.b) = 0 then g.c else 0)
  have hab : ∀ c g : ExtraspecialGroup p m, (c * g * c⁻¹).a = g.a ∧ (c * g * c⁻¹).b = g.b := by
    intro c g
    constructor
    · simp only [ExtraspecialGroup.mul_a, ExtraspecialGroup.inv_a]; abel
    · simp only [ExtraspecialGroup.mul_b, ExtraspecialGroup.inv_b]; abel
  have hcen : ∀ c g : ExtraspecialGroup p m, g.a = 0 → g.b = 0 → c * g * c⁻¹ = g := by
    intro c g ha hb
    have h := (ExtraspecialGroup.mem_center_iff g).mpr ⟨ha, hb⟩ c
    rw [← h, mul_assoc, mul_inv_cancel, mul_one]
  have hf : ∀ g g' : ExtraspecialGroup p m, IsConj g g' → f g = f g' := by
    intro g g' h
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    obtain ⟨ha, hb⟩ := hab c g
    by_cases h0 : g.a = 0 ∧ g.b = 0
    · rw [hcen c g h0.1 h0.2]
    · have h0' : ¬ ((g.a, g.b) = 0) := fun hz => h0 ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
      simp only [f, ha, hb, h0', ite_false]
  let Φ : ConjClasses (ExtraspecialGroup p m) → ((Fin m → ZMod p) × (Fin m → ZMod p)) × ZMod p :=
    Quotient.lift f (fun g g' h => hf g g' h)
  have hΦ : ∀ g, Φ (ConjClasses.mk g) = f g := fun _ => rfl
  have hinj : Function.Injective Φ := by
    intro x y hxy
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨g', rfl⟩ := ConjClasses.mk_surjective y
    rw [hΦ, hΦ] at hxy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨ha, hb⟩, hc⟩ := hxy
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    by_cases h0 : g.a = 0 ∧ g.b = 0
    · have h0' : (g.a, g.b) = 0 := Prod.ext h0.1 h0.2
      have h0'' : (g'.a, g'.b) = 0 := by rw [← ha, ← hb]; exact h0'
      have e1 : (if (g.a, g.b) = 0 then g.c else 0) = g.c := by simp [h0']
      have e2 : (if (g'.a, g'.b) = 0 then g'.c else 0) = g'.c := by simp [h0'']
      rw [e1, e2] at hc
      have : g = g' := by
        cases g; cases g'
        simp only at ha hb hc
        rw [ha, hb, hc]
      rw [this]
    · -- a conjugator shifting the central coordinate by `g'.c - g.c`
      have hcomm : ∀ h : ExtraspecialGroup p m, h * g * h⁻¹ =
          ⟨0, 0, ∑ i, (h.a i * g.b i - g.a i * h.b i)⟩ * g := by
        intro h
        rw [← ExtraspecialGroup.commutator_eq h g]
        group
      have hc' : ∀ h : ExtraspecialGroup p m, (h * g * h⁻¹).c =
          (∑ i, (h.a i * g.b i - g.a i * h.b i)) + g.c := by
        intro h
        rw [hcomm h, ExtraspecialGroup.mul_c]
        simp
      have hne : ∃ i, g.a i ≠ 0 ∨ g.b i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      obtain ⟨i, hi⟩ := hne
      let Δ := g'.c - g.c
      rcases hi with hai | hbi
      · refine isConj_iff.mpr ⟨⟨0, Pi.single i (-Δ / g.a i), 0⟩, ?_⟩
        ext j
        · rw [(hab _ g).1, ha]
        · rw [(hab _ g).2, hb]
        · rw [hc']
          simp only [Pi.zero_apply, zero_mul, zero_sub, Pi.single_apply, mul_ite, mul_zero,
            Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          field_simp
          simp [Δ]
      · refine isConj_iff.mpr ⟨⟨Pi.single i (Δ / g.b i), 0, 0⟩, ?_⟩
        ext j
        · rw [(hab _ g).1, ha]
        · rw [(hab _ g).2, hb]
        · rw [hc']
          simp only [Pi.zero_apply, mul_zero, sub_zero, Pi.single_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          field_simp
          simp [Δ]
  -- the image lies in two pieces
  let S : Finset (((Fin m → ZMod p) × (Fin m → ZMod p)) × ZMod p) :=
    (Finset.univ.filter (· ≠ 0)) ×ˢ {0} ∪ {0} ×ˢ Finset.univ
  have himg : Finset.univ.image Φ ⊆ S := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective y
    rw [hΦ]
    by_cases h0 : (g.a, g.b) = 0
    · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      simpa [f] using h0
    · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · simpa [f] using h0
      · simp [f, h0]
  have h1 := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
  have h2 : S.card ≤ (p ^ (2 * m) - 1) + p := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
      Finset.card_univ, ZMod.card, mul_one, one_mul, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_add, show m + m = 2 * m by ring]
  rw [Nat.card_eq_fintype_card]
  exact h1.trans h2

theorem main (p m : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (_hm : 0 < m) (R : Type) [Field R] :
    (2 * p ^ (2 * m + 1) - p ^ (2 * m) - p + 1) ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.extraspecialGroupAlgebraMultiplication p m _hp _hm R)) := by
  have h : 2 * Nat.card (ExtraspecialGroup p m) - Nat.card (ConjClasses (ExtraspecialGroup p m)) ≤
      OpenTanuki.StraightLine.multiplicativeComplexity
        (OpenTanuki.bilinearPolynomials (Catalogue.extraspecialGroupAlgebraMultiplication p m _hp _hm R)) :=
    two_mul_card_sub_le_multiplicativeComplexity_monoidAlgebra R _
  have hk := card_conjClasses_extraspecial_le p m
  have hG : Nat.card (ExtraspecialGroup p m) = p ^ (2 * m + 1) := by
    rw [Nat.card_eq_fintype_card, ExtraspecialGroup.card_eq]
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hP : p ≤ p ^ (2 * m) := Nat.le_self_pow (by omega) p
  have h1 : p ^ (2 * m) + p ≤ p ^ (2 * m + 1) := by
    rw [pow_succ]
    nlinarith
  generalize OpenTanuki.StraightLine.multiplicativeComplexity
      (OpenTanuki.bilinearPolynomials (Catalogue.extraspecialGroupAlgebraMultiplication p m _hp _hm R)) = M at h ⊢
  generalize p ^ (2 * m + 1) = X at *
  generalize p ^ (2 * m) = P at *
  omega

end GroupAlgebras.R022357