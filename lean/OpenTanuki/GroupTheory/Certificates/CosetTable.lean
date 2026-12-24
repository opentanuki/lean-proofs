import OpenTanuki.GroupTheory.Certificates.Presentation
import OpenTanuki.Structures.TableChecks
import Mathlib.Algebra.Group.Action.End

/-! Finite coset tables for presented groups. The action gives distinct cosets and the
transition witnesses prove that the listed representatives cover the quotient. -/

namespace OpenTanuki.GroupTheory

open Structures

variable {r n : ℕ} {relations generators : List (GroupWord r)}

/-- Images of presentation generators on coset labels, together with representatives and
a subgroup word and relator derivation for each signed transition. -/
structure CosetTable (r n : ℕ) (relations generators : List (GroupWord r)) where
  base : Fin n
  images : Fin r → Equiv.Perm (Fin n)
  representative : Fin n → GroupWord r
  subgroupWord : Fin r → Bool → Fin n → GroupWord generators.length
  derivation : Fin r → Bool → Fin n → RelatorWitness r relations

namespace CosetTable

variable (T : CosetTable r n relations generators)

local notation "P" => PresentedGroup (presentationRelations relations)
local notation "pr" => PresentedGroup.mk (presentationRelations relations)

/-- The subgroup whose cosets the table describes. -/
def subgroup (relations generators : List (GroupWord r)) :
    Subgroup (PresentedGroup (presentationRelations relations)) :=
  Subgroup.closure {g | ∃ w ∈ generators, PresentedGroup.mk _ (FreeGroup.mk w) = g}

private def representativeValue (i : Fin n) : P := pr (FreeGroup.mk (T.representative i))

private def signedImage (a : Fin r) (b : Bool) : Equiv.Perm (Fin n) :=
  if b then T.images a else (T.images a)⁻¹

private def transition (a : Fin r) (b : Bool) (i : Fin n) : FreeGroup (Fin r) :=
  (FreeGroup.mk (T.representative (T.signedImage a b i)))⁻¹ *
    FreeGroup.mk [(a, b)] * FreeGroup.mk (T.representative i)

private def witnessValue (a : Fin r) (b : Bool) (i : Fin n) : FreeGroup (Fin r) :=
  wordValue (fun c => FreeGroup.mk (generators.get c)) (T.subgroupWord a b i)

private def checkTransition (a : Fin r) (b : Bool) (i : Fin n) : Bool :=
  checkPresentedEq relations (T.transition a b i) (T.witnessValue a b i) (T.derivation a b i)

/-- Check the group action, the representatives, and the signed transition witnesses. -/
def check : Bool :=
  checkRelators relations T.images &&
  (decide (T.representative T.base = []) &&
  ((generators.all fun w => decide (wordValue T.images w T.base = T.base)) &&
  (OpTable.all (fun i => decide (wordValue T.images (T.representative i) T.base = i)) &&
   OpTable.all fun a => OpTable.all fun i => T.checkTransition a true i && T.checkTransition a false i)))

private theorem check_iff : T.check = true ↔
    checkRelators relations T.images = true ∧ T.representative T.base = [] ∧
    (∀ w ∈ generators, wordValue T.images w T.base = T.base) ∧
    (∀ i, wordValue T.images (T.representative i) T.base = i) ∧
    (∀ a i, T.checkTransition a true i = true ∧ T.checkTransition a false i = true) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, OpTable.all_eq_true]

private theorem witnessValue_mem (a : Fin r) (b : Bool) (i : Fin n) :
    pr (T.witnessValue a b i) ∈ subgroup relations generators := by
  unfold witnessValue wordValue
  rw [map_list_prod, List.map_map]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨⟨j, sign⟩, -, rfl⟩ := List.mem_map.mp hg
  have hj : pr (FreeGroup.mk (generators.get j)) ∈ subgroup relations generators :=
    Subgroup.subset_closure ⟨_, List.get_mem _ _, rfl⟩
  cases sign
  · simpa only [Function.comp_apply, Bool.cond_false, map_inv] using
      (subgroup relations generators).inv_mem hj
  · exact hj

private theorem transition_mem (h : T.check = true) (a : Fin r) (b : Bool) (i : Fin n) :
    (T.representativeValue (T.signedImage a b i))⁻¹ *
      pr (FreeGroup.mk [(a, b)]) * T.representativeValue i ∈ subgroup relations generators := by
  have h' := ((T.check_iff.mp h).2.2.2.2) a i
  have ht : T.checkTransition a b i = true := by
    cases b
    · exact h'.2
    · exact h'.1
  have he := checkPresentedEq_sound relations _ _ _ ht
  have hm := T.witnessValue_mem a b i
  rw [← he] at hm
  simpa only [transition, map_mul, map_inv, representativeValue] using hm

private theorem representative_complete (h : T.check = true) (x : P) :
    ∃ i, (T.representativeValue i)⁻¹ * x ∈ subgroup relations generators := by
  have covers (w : GroupWord r) :
      ∃ i, (T.representativeValue i)⁻¹ * pr (FreeGroup.mk w) ∈ subgroup relations generators := by
    induction w with
    | nil =>
      refine ⟨T.base, ?_⟩
      rw [representativeValue, (T.check_iff.mp h).2.1, inv_mul_cancel]
      exact (subgroup relations generators).one_mem
    | cons a w ih =>
      obtain ⟨a, b⟩ := a
      obtain ⟨i, hi⟩ := ih
      let j := T.signedImage a b i
      refine ⟨j, ?_⟩
      have ht := T.transition_mem h a b i
      change (T.representativeValue j)⁻¹ *
        pr (FreeGroup.mk [(a, b)] * FreeGroup.mk w) ∈ subgroup relations generators
      rw [map_mul]
      convert (subgroup relations generators).mul_mem ht hi using 1
      dsimp only [j]
      group
  refine PresentedGroup.induction_on
    (C := fun x => ∃ i, (T.representativeValue i)⁻¹ * x ∈ subgroup relations generators) x ?_
  intro g
  exact Quot.inductionOn g covers

/-- The labels give the left cosets of the subgroup, in their certified order. -/
noncomputable def cosetEquiv (h : T.check = true) : Fin n ≃ (P ⧸ subgroup relations generators) := by
  let f : Fin n → (P ⧸ subgroup relations generators) :=
    fun i => QuotientGroup.mk (T.representativeValue i)
  obtain ⟨hrel, _, hfix, hreach, _⟩ := T.check_iff.mp h
  let φ := presentationHom relations T.images hrel
  let K := (MulAction.stabilizer (Equiv.Perm (Fin n)) T.base).comap φ
  have hK : subgroup relations generators ≤ K := (Subgroup.closure_le K).2 fun g hg => by
    obtain ⟨w, hw, rfl⟩ := hg
    change φ (pr (FreeGroup.mk w)) T.base = T.base
    rw [presentationHom_apply_word]
    exact hfix w hw
  have hr (i : Fin n) : φ (T.representativeValue i) T.base = i := by
    change presentationHom relations T.images hrel (pr (FreeGroup.mk (T.representative i))) T.base = i
    rw [presentationHom_apply_word]
    exact hreach i
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    have hx := hK (QuotientGroup.eq.mp hij)
    change φ ((T.representativeValue i)⁻¹ * T.representativeValue j) T.base = T.base at hx
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, hr] at hx
    change (φ (T.representativeValue i)).symm j = T.base at hx
    apply (φ (T.representativeValue i)).symm.injective
    exact ((congrArg (φ (T.representativeValue i)).symm (hr i).symm).trans
      (Equiv.symm_apply_apply _ _)).trans hx.symm
  · intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨i, hi⟩ := T.representative_complete h x
    exact ⟨i, QuotientGroup.eq.mpr hi⟩

/-- The order of the coset table is the index of the specified subgroup. -/
theorem index_eq (h : T.check = true) : (subgroup relations generators).index = n := by
  rw [Subgroup.index_eq_card, ← Nat.card_congr (T.cosetEquiv h), Nat.card_fin]

/-- A checked index and the order of the subgroup give the order of the presented group. -/
theorem card_eq (h : T.check = true) : Nat.card P = n * Nat.card (subgroup relations generators) := by
  rw [← T.index_eq h, Subgroup.index_mul_card]

end CosetTable

end OpenTanuki.GroupTheory
