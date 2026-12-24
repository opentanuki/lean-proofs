import OpenTanuki.GroupTheory.PermGroup
import OpenTanuki.GroupTheory.Certificates.GapStbc
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group

/-! A Schreier–Sims certificate records transversal words and stabilizer generators.
Passing the local Schreier checks proves that the levels describe the pointwise stabilizers
of successive base segments. Sifting then decides membership and ranks the group elements. -/

namespace OpenTanuki.GroupTheory.PermGroup

open scoped Pointwise

/-- One base point, its nonidentity transversal words, and the generators for its stabilizer
at this level. All words use the original generators. -/
structure SchreierLevel (n k : ℕ) where
  /-- The point stabilized at this level. -/
  basePoint : Fin n
  /-- The representatives other than the identity, in enumeration order. -/
  representatives : List (GroupWord k)
  /-- The generators for the next level. -/
  stabilizerGenerators : List (GroupWord k)

/-- A proposed base and strong generating set with transversal representatives. -/
abbrev SchreierCertificate (n k : ℕ) := List (SchreierLevel n k)

private def fixing {n : ℕ} (gens : List (Equiv.Perm (Fin n))) (earlier : List (Fin n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  permutationSubgroup gens ⊓ fixingSubgroup (Equiv.Perm (Fin n)) {p | p ∈ earlier}

private theorem mem_fixing_iff {n : ℕ} {gens : List (Equiv.Perm (Fin n))}
    {earlier : List (Fin n)} {g : Equiv.Perm (Fin n)} :
    g ∈ fixing gens earlier ↔ g ∈ permutationSubgroup gens ∧ ∀ p ∈ earlier, g p = p := by
  simp only [fixing, Subgroup.mem_inf, mem_fixingSubgroup_iff, Set.mem_ofPred_eq, Equiv.Perm.smul_def]

private theorem fixing_nil {n : ℕ} (gens : List (Equiv.Perm (Fin n))) :
    fixing gens [] = permutationSubgroup gens := by
  ext g
  simp only [mem_fixing_iff, List.not_mem_nil, false_implies, implies_true, and_true]

private def atPivot {n : ℕ} (b : Fin n) (strong : List (Equiv.Perm (Fin n))) :
    List (Equiv.Perm (Fin n)) :=
  strong.filter fun s =>
    decide ((List.finRange n).find? (fun i => decide (s i ≠ i)) = some b)

private def pivotLevel {n : ℕ} (strong : List (Equiv.Perm (Fin n))) (b : Fin n) :
    GAP.Stbc.StabLevel (Fin n) where
  basePoint := b
  orbit := b :: (atPivot b strong).map (fun s => s b)
  generators := atPivot b strong
  invTransversal y :=
    if y = b then some 1
    else ((atPivot b strong).find? (fun s => decide (s b = y))).map (·⁻¹)

private def siftPivots {n : ℕ} (strong : List (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) : Bool :=
  GAP.Stbc.membershipTestKnownBase ((List.finRange n).map (pivotLevel strong)) g

private theorem siftPivots_sound {n : ℕ} (strong : List (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) (h : siftPivots strong g = true) :
    g ∈ permutationSubgroup strong := by
  refine GAP.Stbc.membershipTestKnownBase_sound _ g _ ?_ h
  intro L hL y t ht
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hL
  change (if y = b then some 1
    else ((atPivot b strong).find? (fun s => decide (s b = y))).map (·⁻¹)) = some t at ht
  split_ifs at ht
  · cases ht
    exact (permutationSubgroup strong).one_mem
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp ht
    have hmem : s ∈ strong := (List.mem_filter.mp (List.mem_of_find?_eq_some hs)).1
    exact (permutationSubgroup strong).inv_mem (Subgroup.subset_closure hmem)

namespace SchreierLevel

/-- The transversal words in order, beginning with the empty word. -/
def transversalWords {n k : ℕ} (L : SchreierLevel n k) : List (GroupWord k) := [] :: L.representatives

private def firstIndex {n k : ℕ} (L : SchreierLevel n k) : Fin L.transversalWords.length :=
  ⟨0, Nat.zero_lt_succ _⟩

variable {n : ℕ} (gens : List (Equiv.Perm (Fin n)))
variable (L : SchreierLevel n gens.length)

/-- The permutation represented by a transversal word at the given index. -/
def representative (i : Fin (L.transversalWords).length) : Equiv.Perm (Fin n) :=
  wordValue gens.get ((L.transversalWords).get i)

@[simp] private theorem representative_first : L.representative gens L.firstIndex = 1 :=
  rfl

private def nextGenerators : List (Equiv.Perm (Fin n)) :=
  L.stabilizerGenerators.map (wordValue gens.get)

private def findIndex (a : Fin n) : Option (Fin (L.transversalWords).length) :=
  (List.finRange (L.transversalWords).length).find?
    fun i => decide (L.representative gens i L.basePoint = a)

private theorem findIndex_sound {a : Fin n} {i : Fin (L.transversalWords).length}
    (h : L.findIndex gens a = some i) : L.representative gens i L.basePoint = a := by
  apply of_decide_eq_true
  exact List.find?_some (p := fun j => decide (L.representative gens j L.basePoint = a)) h

private theorem findIndex_exists {a : Fin n} (i : Fin (L.transversalWords).length)
    (hi : L.representative gens i L.basePoint = a) : (L.findIndex gens a).isSome = true := by
  cases h : L.findIndex gens a with
  | none =>
    have hfalse := List.find?_eq_none.mp h i (by simp)
    exact (hfalse (decide_eq_true hi)).elim
  | some _ => rfl

/-- This level in the GAP stabilizer-chain interface, with inverse representatives for sifting. -/
def toStabLevel (strong : List (Equiv.Perm (Fin n))) : GAP.Stbc.StabLevel (Fin n) where
  basePoint := L.basePoint
  orbit := (List.finRange (L.transversalWords).length).map
    (fun i => L.representative gens i L.basePoint)
  generators := strong
  invTransversal a := (L.findIndex gens a).map (fun i => (L.representative gens i)⁻¹)

private def edgeCheck (s : Equiv.Perm (Fin n)) (i : Fin (L.transversalWords).length) : Bool :=
  match L.findIndex gens (s (L.representative gens i L.basePoint)) with
  | none => false
  | some j =>
    let residual := (L.representative gens j)⁻¹ * s * L.representative gens i
    decide (residual = 1 ∨ residual ∈ L.nextGenerators gens) ||
      siftPivots (L.nextGenerators gens) residual

private theorem edgeCheck_sound {s : Equiv.Perm (Fin n)} {i : Fin (L.transversalWords).length}
    (h : L.edgeCheck gens s i = true) :
    ∃ j, (L.representative gens j)⁻¹ * s * L.representative gens i ∈
      permutationSubgroup (L.nextGenerators gens) := by
  unfold edgeCheck at h
  split at h
  · contradiction
  · rename_i j hj
    refine ⟨j, ?_⟩
    rcases Bool.or_eq_true_iff.mp h with hd | hsift
    · rcases of_decide_eq_true hd with h1 | hgen
      · rw [h1]
        exact (permutationSubgroup (L.nextGenerators gens)).one_mem
      · exact Subgroup.subset_closure hgen
    · exact siftPivots_sound _ _ hsift

private def checkStep (earlier : List (Fin n)) (strong : List (Equiv.Perm (Fin n))) : Bool :=
  decide (∀ i j, L.representative gens i L.basePoint = L.representative gens j L.basePoint → i = j) &&
    (List.finRange (L.transversalWords).length).all
      (fun i => earlier.all fun p => decide (L.representative gens i p = p)) &&
    (L.nextGenerators gens).all (fun s => (L.basePoint :: earlier).all fun p => decide (s p = p)) &&
    (strong ++ strong.map (·⁻¹)).all
      (fun s => (List.finRange (L.transversalWords).length).all (L.edgeCheck gens s))

private structure StepValid (earlier : List (Fin n)) (strong : List (Equiv.Perm (Fin n))) : Prop where
  distinct : Function.Injective fun i => L.representative gens i L.basePoint
  representatives_fix : ∀ i p, p ∈ earlier → L.representative gens i p = p
  next_fix : ∀ s ∈ L.nextGenerators gens, ∀ p ∈ L.basePoint :: earlier, s p = p
  edge : ∀ s ∈ strong ++ strong.map (·⁻¹), ∀ i, L.edgeCheck gens s i = true

private theorem checkStep_sound {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.checkStep gens earlier strong = true) : L.StepValid gens earlier strong := by
  simp only [checkStep, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem schreier_cover {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) {g : Equiv.Perm (Fin n)}
    (hg : g ∈ permutationSubgroup strong) :
    ∃ i, (L.representative gens i)⁻¹ * g ∈ permutationSubgroup (L.nextGenerators gens) := by
  let H := permutationSubgroup (L.nextGenerators gens)
  have step (s : Equiv.Perm (Fin n)) (hs : s ∈ strong ++ strong.map (·⁻¹))
      (x : Equiv.Perm (Fin n)) (hx : ∃ i, (L.representative gens i)⁻¹ * x ∈ H) :
      ∃ j, (L.representative gens j)⁻¹ * (s * x) ∈ H := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := L.edgeCheck_sound gens (h.edge s hs i)
    refine ⟨j, ?_⟩
    convert H.mul_mem hj hi using 1
    group
  refine Subgroup.closure_induction_left (p := fun x _ =>
    ∃ i, (L.representative gens i)⁻¹ * x ∈ H) ?_ ?_ ?_ hg
  · exact ⟨L.firstIndex, by simpa only [representative_first, inv_one, one_mul] using H.one_mem⟩
  · intro s hs x _ hx
    exact step s (List.mem_append_left _ hs) x hx
  · intro s hs x _ hx
    exact step s⁻¹ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)) x hx

private theorem next_le_fixing {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) :
    permutationSubgroup (L.nextGenerators gens) ≤ fixing gens (L.basePoint :: earlier) := by
  apply (Subgroup.closure_le _).mpr
  intro s hs
  refine mem_fixing_iff.mpr ⟨?_, h.next_fix s hs⟩
  change s ∈ L.nextGenerators gens at hs
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hs
  exact wordValue_mem gens w

private theorem representative_mem_fixing {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) (i : Fin (L.transversalWords).length) :
    L.representative gens i ∈ fixing gens earlier :=
  mem_fixing_iff.mpr ⟨wordValue_mem _ _, h.representatives_fix i⟩

private theorem image_of_residual_mem {earlier : List (Fin n)}
    {g : Equiv.Perm (Fin n)} {i : Fin (L.transversalWords).length}
    (h : (L.representative gens i)⁻¹ * g ∈ fixing gens (L.basePoint :: earlier)) :
    L.representative gens i L.basePoint = g L.basePoint := by
  have hres := (mem_fixing_iff.mp h).2 L.basePoint List.mem_cons_self
  change (L.representative gens i).symm (g L.basePoint) = L.basePoint at hres
  simpa only [Equiv.apply_symm_apply] using (congrArg (L.representative gens i) hres).symm

private theorem next_eq_fixing {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) (hstrong : permutationSubgroup strong = fixing gens earlier) :
    permutationSubgroup (L.nextGenerators gens) = fixing gens (L.basePoint :: earlier) := by
  apply le_antisymm (L.next_le_fixing gens h)
  intro g hg
  have hgEarlier : g ∈ fixing gens earlier := by
    obtain ⟨hgen, hfix⟩ := mem_fixing_iff.mp hg
    exact mem_fixing_iff.mpr ⟨hgen, fun p hp => hfix p (List.mem_cons_of_mem _ hp)⟩
  obtain ⟨i, hi⟩ := L.schreier_cover gens h (hstrong.symm ▸ hgEarlier)
  have himage := L.image_of_residual_mem gens (L.next_le_fixing gens h hi)
  have hbase := (mem_fixing_iff.mp hg).2 L.basePoint List.mem_cons_self
  have hisame : i = L.firstIndex := h.distinct <| by
    simpa only [hbase, representative_first, Equiv.Perm.one_apply] using himage
  simpa only [hisame, representative_first, inv_one, one_mul] using hi

private theorem findIndex_of_mem_fixing {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) (hstrong : permutationSubgroup strong = fixing gens earlier)
    (g : fixing gens earlier) : (L.findIndex gens (g.val L.basePoint)).isSome = true := by
  have hg : g.val ∈ permutationSubgroup strong := by
    rw [hstrong]
    exact g.property
  obtain ⟨i, hi⟩ := L.schreier_cover gens h hg
  exact L.findIndex_exists gens i (L.image_of_residual_mem gens (L.next_le_fixing gens h hi))

private def stepIndex {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) (hstrong : permutationSubgroup strong = fixing gens earlier)
    (g : fixing gens earlier) : Fin (L.transversalWords).length :=
  (L.findIndex gens (g.val L.basePoint)).get (L.findIndex_of_mem_fixing gens h hstrong g)

private theorem stepIndex_image {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) (hstrong : permutationSubgroup strong = fixing gens earlier)
    (g : fixing gens earlier) :
    L.representative gens (L.stepIndex gens h hstrong g) L.basePoint = g.val L.basePoint :=
  L.findIndex_sound gens (Option.eq_some_of_isSome (L.findIndex_of_mem_fixing gens h hstrong g))

private theorem residual_mem_fixing {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) (hstrong : permutationSubgroup strong = fixing gens earlier)
    (g : fixing gens earlier) :
    (L.representative gens (L.stepIndex gens h hstrong g))⁻¹ * g.val ∈ fixing gens (L.basePoint :: earlier) := by
  let t := L.representative gens (L.stepIndex gens h hstrong g)
  have ht : t ∈ fixing gens earlier := L.representative_mem_fixing gens h _
  have hr := (fixing gens earlier).mul_mem ((fixing gens earlier).inv_mem ht) g.property
  refine mem_fixing_iff.mpr ⟨(mem_fixing_iff.mp hr).1, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · change t.symm (g.val L.basePoint) = L.basePoint
    rw [← L.stepIndex_image gens h hstrong g, Equiv.symm_apply_apply]
  · exact (mem_fixing_iff.mp hr).2 p hp

private theorem fixing_cons_le (earlier : List (Fin n)) :
    fixing gens (L.basePoint :: earlier) ≤ fixing gens earlier := by
  intro g hg
  obtain ⟨hgen, hfix⟩ := mem_fixing_iff.mp hg
  exact mem_fixing_iff.mpr ⟨hgen, fun p hp => hfix p (List.mem_cons_of_mem _ hp)⟩

private def stepEquiv {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : L.StepValid gens earlier strong) (hstrong : permutationSubgroup strong = fixing gens earlier) :
    fixing gens earlier ≃ Fin (L.transversalWords).length × fixing gens (L.basePoint :: earlier) where
  toFun g :=
    (L.stepIndex gens h hstrong g,
      ⟨(L.representative gens (L.stepIndex gens h hstrong g))⁻¹ * g.val,
        L.residual_mem_fixing gens h hstrong g⟩)
  invFun x :=
    ⟨L.representative gens x.1 * x.2.val,
      (fixing gens earlier).mul_mem (L.representative_mem_fixing gens h x.1)
        (L.fixing_cons_le gens earlier x.2.property)⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv := by
    rintro ⟨i, g⟩
    let t := L.representative gens i
    let p : fixing gens earlier := ⟨t * g.val,
      (fixing gens earlier).mul_mem (L.representative_mem_fixing gens h i)
        (L.fixing_cons_le gens earlier g.property)⟩
    have hp : p.val L.basePoint = t L.basePoint := by
      change t (g.val L.basePoint) = t L.basePoint
      rw [(mem_fixing_iff.mp g.property).2 _ List.mem_cons_self]
    have hi : L.stepIndex gens h hstrong p = i :=
      h.distinct ((L.stepIndex_image gens h hstrong p).trans hp)
    apply Prod.ext hi
    apply Subtype.ext
    change (L.representative gens (L.stepIndex gens h hstrong p))⁻¹ * (t * g.val) = g.val
    rw [hi, inv_mul_cancel_left]

end SchreierLevel

namespace SchreierCertificate

variable {n k : ℕ}

/-- The product of the proposed basic orbit lengths. -/
def order : SchreierCertificate n k → ℕ
  | [] => 1
  | L :: rest => L.transversalWords.length * order rest

/-- Return the word of the given mixed-radix rank in the transversal product. -/
def wordOfRank : (c : SchreierCertificate n k) → Fin (order c) → GroupWord k
  | [], _ => []
  | L :: rest, i =>
    let pair := finProdFinEquiv.symm i
    L.transversalWords.get pair.1 ++ wordOfRank rest pair.2

variable (gens : List (Equiv.Perm (Fin n)))

private def toStabChainAux (strong : List (Equiv.Perm (Fin n))) :
    SchreierCertificate n gens.length → GAP.Stbc.StabChain (Fin n)
  | [] => []
  | L :: rest => L.toStabLevel gens strong :: toStabChainAux (L.nextGenerators gens) rest

/-- The GAP stabilizer chain represented by the certificate. -/
def toStabChain (c : SchreierCertificate n gens.length) : GAP.Stbc.StabChain (Fin n) :=
  toStabChainAux gens gens c

private def checkAux (earlier : List (Fin n)) (strong : List (Equiv.Perm (Fin n))) :
    SchreierCertificate n gens.length → Bool
  | [] => strong.all fun s => decide (s = 1)
  | L :: rest => L.checkStep gens earlier strong &&
      checkAux (L.basePoint :: earlier) (L.nextGenerators gens) rest

/-- Check the listed transversals and sift Schreier residues through the next stabilizer's
generators at each level, ending with a trivial stabilizer. -/
def check (c : SchreierCertificate n gens.length) : Bool := checkAux gens [] gens c

private theorem fixing_eq_one_of_end {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (h : checkAux gens earlier strong [] = true)
    (hstrong : permutationSubgroup strong = fixing gens earlier) (g : fixing gens earlier) :
    g.val = 1 := by
  have hgens : ∀ s ∈ strong, s = 1 := by
    simpa only [checkAux, List.all_eq_true, decide_eq_true_eq] using h
  have hbot : permutationSubgroup strong ≤ ⊥ :=
    (Subgroup.closure_le _).mpr fun s hs => Subgroup.mem_bot.mpr (hgens s hs)
  have hg : g.val ∈ permutationSubgroup strong := by
    rw [hstrong]
    exact g.property
  exact Subgroup.mem_bot.mp (hbot hg)

private def enumerateAux (earlier : List (Fin n)) (strong : List (Equiv.Perm (Fin n))) :
    (c : SchreierCertificate n gens.length) → checkAux gens earlier strong c = true →
      permutationSubgroup strong = fixing gens earlier → fixing gens earlier ≃ Fin (order c)
  | [], h, hstrong =>
    { toFun := fun _ => (0 : Fin 1)
      invFun := fun _ => 1
      left_inv := fun g => Subtype.ext (fixing_eq_one_of_end gens h hstrong g).symm
      right_inv := fun _ => @Subsingleton.elim (Fin 1) inferInstance _ _ }
  | L :: rest, h, hstrong =>
    let hcheck := Bool.and_eq_true_iff.mp h
    let hStep := L.checkStep_sound gens hcheck.1
    let liftTail := enumerateAux (L.basePoint :: earlier) (L.nextGenerators gens) rest
      hcheck.2 (L.next_eq_fixing gens hStep hstrong)
    (L.stepEquiv gens hStep hstrong).trans
      (((Equiv.refl _).prodCongr liftTail).trans finProdFinEquiv)

/-- An accepted stabilizer chain enumerates the generated subgroup in transversal order. -/
def enumerate (c : SchreierCertificate n gens.length) (h : check gens c = true) :
    PermGroup n gens ≃ Fin (order c) :=
  (Equiv.subtypeEquivRight fun _ => by rw [fixing_nil]).trans
    (enumerateAux gens [] gens c h (fixing_nil gens).symm)

/-- An accepted stabilizer chain gives a computable finite enumeration of the subgroup. -/
@[instance_reducible] def fintype (c : SchreierCertificate n gens.length) (h : check gens c = true) :
    Fintype (PermGroup n gens) :=
  Fintype.ofEquiv _ (enumerate gens c h).symm

/-- The order of the generated subgroup is the product of the certified orbit lengths. -/
theorem natCard_eq_order (c : SchreierCertificate n gens.length) (h : check gens c = true) :
    Nat.card (PermGroup n gens) = order c :=
  (Nat.card_congr (enumerate gens c h)).trans (Nat.card_fin _)

private theorem representative_chain_mem (c : SchreierCertificate n gens.length)
    (strong : List (Equiv.Perm (Fin n))) :
    GAP.Stbc.ChainInSubgroup (toStabChainAux gens strong c) (permutationSubgroup gens) := by
  induction c generalizing strong with
  | nil => intro L hL; cases hL
  | cons L rest ih =>
    intro M hM a t ht
    rw [toStabChainAux] at hM
    rcases List.mem_cons.mp hM with rfl | hM
    · change (L.findIndex gens a).map (fun i => (L.representative gens i)⁻¹) = some t at ht
      cases h : L.findIndex gens a with
      | none => simp only [h, Option.map_none, reduceCtorEq] at ht
      | some i =>
        simp only [h, Option.map_some, Option.some.injEq] at ht
        rw [← ht]
        exact (permutationSubgroup gens).inv_mem (wordValue_mem _ _)
    · exact ih _ M hM a t ht

private theorem siftFull_one {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (c : SchreierCertificate n gens.length) (h : checkAux gens earlier strong c = true)
    (hstrong : permutationSubgroup strong = fixing gens earlier) (g : fixing gens earlier) :
    GAP.Stbc.siftFull (toStabChainAux gens strong c) g.val = some 1 := by
  induction c generalizing earlier strong with
  | nil => exact congrArg some (fixing_eq_one_of_end gens h hstrong g)
  | cons L rest ih =>
    let hcheck := Bool.and_eq_true_iff.mp h
    let hStep := L.checkStep_sound gens hcheck.1
    let i := L.stepIndex gens hStep hstrong g
    have hi : L.findIndex gens (g.val L.basePoint) = some i :=
      Option.eq_some_of_isSome (L.findIndex_of_mem_fixing gens hStep hstrong g)
    rw [toStabChainAux, GAP.Stbc.siftFull, GAP.Stbc.siftOneLevel]
    simp only [SchreierLevel.toStabLevel, hi, Option.map_some]
    exact ih hcheck.2 (L.next_eq_fixing gens hStep hstrong)
      ⟨(L.representative gens i)⁻¹ * g.val, L.residual_mem_fixing gens hStep hstrong g⟩

/-- Test a permutation by sifting in the certificate's GAP stabilizer chain. -/
def membershipTest (c : SchreierCertificate n gens.length) (g : Equiv.Perm (Fin n)) : Bool :=
  GAP.Stbc.membershipTestKnownBase (toStabChain gens c) g

/-- Sifting in an accepted chain decides membership in the generated subgroup. -/
theorem membershipTest_iff (c : SchreierCertificate n gens.length) (h : check gens c = true)
    (g : Equiv.Perm (Fin n)) :
    membershipTest gens c g = true ↔ g ∈ permutationSubgroup gens := by
  constructor
  · exact GAP.Stbc.membershipTestKnownBase_sound _ _ _ (representative_chain_mem gens c gens)
  · intro hg
    let p : fixing gens [] := ⟨g, mem_fixing_iff.mpr ⟨hg, fun _ hmem => (List.not_mem_nil hmem).elim⟩⟩
    have hsift := siftFull_one gens c (earlier := []) (strong := gens) h (fixing_nil gens).symm p
    change GAP.Stbc.siftFull (toStabChain gens c) g = some 1 at hsift
    simp only [membershipTest, GAP.Stbc.membershipTestKnownBase, hsift, decide_true]

private theorem wordValue_wordOfRank_aux {earlier : List (Fin n)} {strong : List (Equiv.Perm (Fin n))}
    (c : SchreierCertificate n gens.length) (h : checkAux gens earlier strong c = true)
    (hstrong : permutationSubgroup strong = fixing gens earlier) (i : Fin (order c)) :
    wordValue gens.get (wordOfRank c i) = ((enumerateAux gens earlier strong c h hstrong).symm i).val := by
  induction c generalizing earlier strong with
  | nil => rfl
  | cons L rest ih =>
    let hcheck := Bool.and_eq_true_iff.mp h
    let hStep := L.checkStep_sound gens hcheck.1
    let pair := finProdFinEquiv.symm i
    rw [wordOfRank, wordValue, List.map_append, List.prod_append]
    change L.representative gens pair.1 * wordValue gens.get (wordOfRank rest pair.2) =
      L.representative gens pair.1 * _
    rw [ih hcheck.2 (L.next_eq_fixing gens hStep hstrong)]
    rfl

/-- The word of a certified rank evaluates to the permutation at that rank. -/
theorem wordValue_wordOfRank (c : SchreierCertificate n gens.length) (h : check gens c = true)
    (i : Fin (order c)) :
    wordValue gens.get (wordOfRank c i) = ((enumerate gens c h).symm i).val :=
  wordValue_wordOfRank_aux gens c h (fixing_nil gens).symm i

/-- Return a word in the given generators when sifting accepts the permutation. -/
def witnessWord? (c : SchreierCertificate n gens.length) (h : check gens c = true)
    (g : Equiv.Perm (Fin n)) : Option (GroupWord gens.length) :=
  if hmem : membershipTest gens c g = true then
    some (wordOfRank c (enumerate gens c h ⟨g, (membershipTest_iff gens c h g).mp hmem⟩))
  else none

/-- The word search returns a word exactly for members of the generated subgroup. -/
theorem witnessWord?_isSome_iff (c : SchreierCertificate n gens.length) (h : check gens c = true)
    (g : Equiv.Perm (Fin n)) :
    (witnessWord? gens c h g).isSome = true ↔ g ∈ permutationSubgroup gens := by
  rw [← membershipTest_iff gens c h g]
  by_cases hmem : membershipTest gens c g = true <;> simp [witnessWord?, hmem]

/-- A returned witness word evaluates to the requested permutation. -/
theorem wordValue_witnessWord? (c : SchreierCertificate n gens.length) (h : check gens c = true)
    {g : Equiv.Perm (Fin n)} {w : GroupWord gens.length} (hw : witnessWord? gens c h g = some w) :
    wordValue gens.get w = g := by
  unfold witnessWord? at hw
  split at hw
  · rename_i hmem
    cases hw
    rw [wordValue_wordOfRank gens c h, Equiv.symm_apply_apply]
  · contradiction

end SchreierCertificate

end OpenTanuki.GroupTheory.PermGroup
