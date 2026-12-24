import OpenTanuki.Structures.LoopVarieties
import Mathlib.Tactic.Group

/-! Testing the automorphic loop property on the permutations obtained by normalizing
translations. These generate the stabilizer of the identity in the multiplication group. -/

namespace OpenTanuki.Structures

open Quasigroup

namespace Loop

variable {L : Type*} [Loop L]

/-- Normalize a permutation at an element by using left translations as representatives. -/
def normalizeTranslation (g : Equiv.Perm L) (a : L) : Equiv.Perm L :=
  (mulLeft (g a))⁻¹ * g * mulLeft a

/-- The normalized permutation is computed by a translation, the given map, and a division. -/
theorem normalizeTranslation_apply (g : Equiv.Perm L) (a x : L) :
    normalizeTranslation g a x = g a ∖ₗ g (a * x) := rfl

private theorem normalizeTranslation_one (a : L) :
    normalizeTranslation 1 a = 1 := by
  simp [normalizeTranslation]

private theorem normalizeTranslation_mul (g h : Equiv.Perm L) (a : L) :
    normalizeTranslation (g * h) a = normalizeTranslation g (h a) * normalizeTranslation h a := by
  simp only [normalizeTranslation, Equiv.Perm.mul_apply]
  group

private theorem normalizeTranslation_inv (g : Equiv.Perm L) (a : L) :
    normalizeTranslation g⁻¹ a = (normalizeTranslation g (g⁻¹ a))⁻¹ := by
  have h := normalizeTranslation_mul g g⁻¹ a
  rw [mul_inv_cancel, normalizeTranslation_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Normalizing a permutation in the multiplication group gives an inner mapping. -/
theorem normalizeTranslation_mem_innerMappingGroup (g : Equiv.Perm L)
    (h : g ∈ multiplicationGroup L) (a : L) :
    normalizeTranslation g a ∈ innerMappingGroup L := by
  have hleft (x : L) : mulLeft x ∈ multiplicationGroup L :=
    Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hleft _)) h) (hleft _), ?_⟩
  change normalizeTranslation g a 1 = 1
  rw [normalizeTranslation_apply, mul_one]
  simpa only [mul_one] using ldiv_mul (g a) (1 : L)

/-- The normalized left and right translations, with all choices of representative point. -/
def normalizedTranslations (L : Type*) [Loop L] : Set (Equiv.Perm L) :=
  Set.range (fun p : L × L => normalizeTranslation (mulLeft p.1) p.2) ∪
    Set.range (fun p : L × L => normalizeTranslation (mulRight p.1) p.2)

/-- The normalized translations generate the inner mapping group. -/
theorem innerMappingGroup_eq_closure_normalized :
    innerMappingGroup L = Subgroup.closure (normalizedTranslations L) := by
  apply le_antisymm
  · intro g hg
    let H := Subgroup.closure (normalizedTranslations L)
    have hn (k : Equiv.Perm L) (hk : k ∈ multiplicationGroup L) :
        ∀ a : L, normalizeTranslation k a ∈ H := by
      induction hk using Subgroup.closure_induction with
      | mem k hk =>
        rcases hk with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · exact fun a => Subgroup.subset_closure (Or.inl ⟨(b, a), rfl⟩)
        · exact fun a => Subgroup.subset_closure (Or.inr ⟨(b, a), rfl⟩)
      | one => intro a; rw [normalizeTranslation_one]; exact H.one_mem
      | mul k l _ _ hk hl =>
        intro a
        rw [normalizeTranslation_mul]
        exact H.mul_mem (hk (l a)) (hl a)
      | inv k _ hk =>
        intro a
        rw [normalizeTranslation_inv]
        exact H.inv_mem (hk (k⁻¹ a))
    have h1 : g 1 = 1 := hg.2
    have hleft : mulLeft (1 : L) = 1 := Equiv.ext fun z => one_mul z
    simpa only [normalizeTranslation, h1, hleft, inv_one, one_mul, mul_one] using hn g hg.1 1
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
    · exact normalizeTranslation_mem_innerMappingGroup _ (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)) b
    · exact normalizeTranslation_mem_innerMappingGroup _ (Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)) b

private theorem preserves_inv (g : Equiv.Perm L)
    (h : ∀ x y : L, g (x * y) = g x * g y) (x y : L) :
    g⁻¹ (x * y) = g⁻¹ x * g⁻¹ y := by
  apply g.injective
  rw [h]
  change g (g.symm (x * y)) = g (g.symm x) * g (g.symm y)
  simp only [Equiv.apply_symm_apply]

/-- All inner permutations preserve multiplication exactly when the normalized left and right
translations preserve it, for every choice of representative point. -/
theorem isALoop_iff_normalized_translations :
    IsALoop L ↔ ∀ a b x y : L,
      (normalizeTranslation (mulLeft a) b (x * y) =
        normalizeTranslation (mulLeft a) b x * normalizeTranslation (mulLeft a) b y) ∧
      (normalizeTranslation (mulRight a) b (x * y) =
        normalizeTranslation (mulRight a) b x * normalizeTranslation (mulRight a) b y) := by
  constructor
  · intro h a b x y
    have left : normalizeTranslation (mulLeft a) b ∈ innerMappingGroup L := by
      rw [innerMappingGroup_eq_closure_normalized]
      exact Subgroup.subset_closure (Or.inl ⟨(a, b), rfl⟩)
    have right : normalizeTranslation (mulRight a) b ∈ innerMappingGroup L := by
      rw [innerMappingGroup_eq_closure_normalized]
      exact Subgroup.subset_closure (Or.inr ⟨(a, b), rfl⟩)
    exact ⟨h.map_mul _ left x y, h.map_mul _ right x y⟩
  · intro h
    let A : Subgroup (Equiv.Perm L) :=
      { carrier := {g | ∀ x y : L, g (x * y) = g x * g y}
        one_mem' := fun _ _ => rfl
        mul_mem' := fun {g k} hg hk x y => by
          simp only [Equiv.Perm.mul_apply, hk x y, hg (k x) (k y)]
        inv_mem' := fun hg => preserves_inv _ hg }
    have hA : innerMappingGroup L ≤ A := by
      rw [innerMappingGroup_eq_closure_normalized, Subgroup.closure_le]
      intro g hg
      rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
      · exact fun x y => (h a b x y).1
      · exact fun x y => (h a b x y).2
    exact ⟨fun g hg => hA hg⟩

end Loop

/-- Every group, regarded as a loop, has automorphic inner mappings. -/
instance (priority := 100) {G : Type*} [Group G] : IsALoop G := by
  apply Loop.isALoop_iff_normalized_translations.mpr
  intro a b x y
  have hl (z : G) : Loop.normalizeTranslation (mulLeft a) b z = z := by
    change (a * b) ∖ₗ (a * (b * z)) = z
    rw [Loop.ldiv_eq_inv_mul]
    group
  have hr (z : G) : Loop.normalizeTranslation (mulRight a) b z = a⁻¹ * z * a := by
    change (b * a) ∖ₗ ((b * z) * a) = a⁻¹ * z * a
    rw [Loop.ldiv_eq_inv_mul]
    group
  refine ⟨by simp only [hl], ?_⟩
  simp only [hr]
  group

end OpenTanuki.Structures
