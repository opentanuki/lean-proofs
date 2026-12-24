import OpenTanuki.Structures.TableChecks
import OpenTanuki.GroupTheory.PermGroup
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.GroupAction.Iwasawa

/-! Finite simplicity checks by normal generation and by the sizes of conjugacy classes, where a
subset-sum mask decides which unions of classes have a size dividing the group order. Iwasawa's
criterion from Mathlib gives simplicity of a perfect group with a faithful primitive action and
an abelian subgroup, normalized by a point stabilizer, whose conjugates generate the group; word
certificates check its hypotheses for an enumerated group. -/

namespace OpenTanuki.GroupTheory

open Structures

variable {n c : ℕ}

/-- Representatives, labels and transporting elements for the conjugacy classes. -/
structure ConjugacyClassData (n c : ℕ) where
  representative : Fin c → Fin n
  classOf : Fin n → Fin c
  conjugator : Fin n → Fin n

private def conjugate {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹

private theorem nontrivial_of_enumeration {G : Type*} (e : G ≃ Fin n) (h : 1 < n) :
    Nontrivial G :=
  ⟨⟨e.symm ⟨0, Nat.zero_lt_of_lt h⟩, e.symm ⟨1, h⟩, fun he =>
    Nat.zero_ne_one (congrArg Fin.val (e.symm.injective he))⟩⟩

/-- The subset sums of a list as the bits of a natural number: bit `k` is set exactly when some
sublist has sum `k`. -/
def subsetSumBits : List ℕ → ℕ
  | [] => 1
  | a :: l => subsetSumBits l ||| (subsetSumBits l <<< a)

/-- Bit `k` of the subset-sum mask is set exactly when some sublist has sum `k`. -/
theorem testBit_subsetSumBits (l : List ℕ) (k : ℕ) :
    (subsetSumBits l).testBit k = true ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = k := by
  induction l generalizing k with
  | nil =>
    simp only [subsetSumBits, List.sublist_nil, exists_eq_left, List.sum_nil]
    cases k with
    | zero => simp only [Nat.testBit_one_zero]
    | succ k => simp [Nat.testBit_succ]
  | cons a l ih =>
    rw [subsetSumBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨hk, t, ht, hs⟩)
      · exact ⟨t, ht.cons a, rfl⟩
      · exact ⟨a :: t, ht.cons_cons a, by rw [List.sum_cons, hs]; omega⟩
    · rintro ⟨t, ht, rfl⟩
      cases ht with
      | cons _ h => exact Or.inl ⟨t, h, rfl⟩
      | cons_cons _ h =>
        refine Or.inr ⟨?_, _, h, ?_⟩ <;> simp only [List.sum_cons] <;> omega

namespace ConjugacyClassData

variable {G : Type*} [Group G] (e : G ≃ Fin n) (s : ConjugacyClassData n c)

/-- The number of elements with the specified conjugacy class label. -/
def classSize (r : Fin c) : ℕ :=
  (Finset.univ.filter fun i => s.classOf i = r).card

/-- The number of elements in a union of the specified classes. -/
def unionSize (classes : Finset (Fin c)) : ℕ :=
  (Finset.univ.filter fun i => s.classOf i ∈ classes).card

/-- Check that each label covers its element and that each conjugate of a representative
has the representative's label. -/
def check [DecidableEq G] : Bool :=
  (OpTable.all fun i => decide (e.symm i =
    conjugate (e.symm (s.conjugator i)) (e.symm (s.representative (s.classOf i))))) &&
  (OpTable.all fun r => OpTable.all fun a => decide
    (s.classOf (e (conjugate (e.symm a) (e.symm (s.representative r)))) = r))

private theorem check_iff [DecidableEq G] : s.check e = true ↔
    (∀ i, e.symm i = conjugate (e.symm (s.conjugator i)) (e.symm (s.representative (s.classOf i)))) ∧
    (∀ r a, s.classOf (e (conjugate (e.symm a) (e.symm (s.representative r)))) = r) := by
  simp only [check, Bool.and_eq_true, OpTable.all_eq_true, decide_eq_true_eq]

/-- The accepted class labels agree exactly on conjugate elements. -/
theorem sameClass_iff [DecidableEq G] (h : s.check e = true) (i j : Fin n) :
    s.classOf i = s.classOf j ↔ ∃ a : G, e.symm i = a * e.symm j * a⁻¹ := by
  obtain ⟨hcover, hlabel⟩ := (s.check_iff e).mp h
  let u := e.symm (s.conjugator i)
  let v := e.symm (s.conjugator j)
  have hi : e.symm i = u * e.symm (s.representative (s.classOf i)) * u⁻¹ := hcover i
  have hj : e.symm j = v * e.symm (s.representative (s.classOf j)) * v⁻¹ := hcover j
  constructor
  · intro he
    refine ⟨u * v⁻¹, ?_⟩
    rw [hi, hj, he]
    group
  · rintro ⟨a, ha⟩
    have hh : e.symm i = conjugate (a * v) (e.symm (s.representative (s.classOf j))) := by
      rw [ha, hj, conjugate]
      group
    have he := hlabel (s.classOf j) (e (a * v))
    rwa [Equiv.symm_apply_apply, ← hh, Equiv.apply_symm_apply] at he

private theorem mem_normal_iff [DecidableEq G] (h : s.check e = true)
    (H : Subgroup G) [H.Normal] (x : G) :
    x ∈ H ↔ e.symm (s.representative (s.classOf (e x))) ∈ H := by
  let a := e.symm (s.conjugator (e x))
  let v := e.symm (s.representative (s.classOf (e x)))
  have hx : x = a * v * a⁻¹ := by
    simpa only [Equiv.symm_apply_apply, conjugate] using ((s.check_iff e).mp h).1 (e x)
  refine ⟨fun hxH => ?_, fun hv => hx ▸ (inferInstance : H.Normal).conj_mem v hv a⟩
  have h := (inferInstance : H.Normal).conj_mem x hxH a⁻¹
  have he : a⁻¹ * x * (a⁻¹)⁻¹ = v := by rw [hx]; group
  rwa [he] at h

/-- The size of a union of classes is the sum of the sizes of the classes. -/
theorem unionSize_eq_sum (classes : Finset (Fin c)) :
    s.unionSize classes = ∑ r ∈ classes, s.classSize r := by
  classical
  rw [unionSize, Finset.card_eq_sum_card_fiberwise (f := s.classOf) (t := classes)
    (s := Finset.univ.filter fun i => s.classOf i ∈ classes)
    (fun i hi => (Finset.mem_filter.mp hi).2)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [classSize, Finset.filter_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h ▸ hr, h⟩⟩

/-- The sizes of the classes other than the given one, in label order. -/
def otherClassSizes (one : Fin c) : List ℕ :=
  ((List.finRange c).filter fun r => r ≠ one).map s.classSize

/-- A union of classes containing the given class has size the size of that class plus a sum of
a sublist of the sizes of the other classes. -/
theorem testBit_unionSize_sub {one : Fin c} {classes : Finset (Fin c)} (hone : one ∈ classes) :
    s.classSize one ≤ s.unionSize classes ∧
      (subsetSumBits (s.otherClassSizes one)).testBit
        (s.unionSize classes - s.classSize one) = true := by
  classical
  let others := ((List.finRange c).filter fun r => r ≠ one).filter fun r => r ∈ classes
  have hnodup : others.Nodup := ((List.nodup_finRange c).filter _).filter _
  have hset : others.toFinset = classes.erase one := by
    ext r
    simp only [others, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_erase]
  have hsum : s.unionSize classes = s.classSize one + (others.map s.classSize).sum := by
    rw [unionSize_eq_sum, ← Finset.add_sum_erase classes _ hone, ← hset,
      List.sum_toFinset _ hnodup]
  refine ⟨hsum ▸ Nat.le_add_right _ _, (testBit_subsetSumBits _ _).mpr
    ⟨others.map s.classSize, (List.filter_sublist).map _, by omega⟩⟩

/-- Check by subset sums that a union of classes containing the identity can have order dividing
the group order only when its size is one or the group order. -/
def checkClassSizes [DecidableEq G] : Bool :=
  decide (1 < n) && s.check e &&
    (List.range n).all fun d => decide (d ∣ n → 1 < d →
      s.classSize (s.classOf (e 1)) ≤ d →
        (subsetSumBits (s.otherClassSizes (s.classOf (e 1)))).testBit
          (d - s.classSize (s.classOf (e 1))) = false)

private theorem unionSize_le (classes : Finset (Fin c)) : s.unionSize classes ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_fin n).le

private theorem unionSize_eq_one_or_eq {one : Fin c} (hn : 1 < n)
    (hsizes : ∀ d < n, d ∣ n → 1 < d → s.classSize one ≤ d →
      (subsetSumBits (s.otherClassSizes one)).testBit (d - s.classSize one) = false)
    {classes : Finset (Fin c)} (hone : one ∈ classes) (hdvd : s.unionSize classes ∣ n) :
    s.unionSize classes = 1 ∨ s.unionSize classes = n := by
  by_cases hfull : s.unionSize classes = n
  · exact Or.inr hfull
  left
  have hlt := lt_of_le_of_ne (s.unionSize_le classes) hfull
  have hzero : s.unionSize classes ≠ 0 := fun hz => by
    rw [hz, zero_dvd_iff] at hdvd
    omega
  by_contra hone'
  obtain ⟨hle, hbit⟩ := s.testBit_unionSize_sub hone
  have hfalse := hsizes _ hlt hdvd (by omega) hle
  rw [hbit] at hfalse
  exact Bool.noConfusion hfalse

/-- The class-size check proves simplicity by Lagrange's theorem. -/
theorem soundClassSizes [DecidableEq G] (h : s.checkClassSizes e = true) : IsSimpleGroup G := by
  classical
  simp only [checkClassSizes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hn, hclasses⟩, hsizes⟩ := h
  let _ : Finite G := Finite.of_equiv (Fin n) e.symm
  have cardG := Nat.card_congr e
  rw [Nat.card_fin] at cardG
  refine { toNontrivial := nontrivial_of_enumeration e hn
           eq_bot_or_eq_top_of_normal := fun H _ => ?_ }
  let classes := Finset.univ.filter fun r => e.symm (s.representative r) ∈ H
  have hm (x : G) : x ∈ H ↔ s.classOf (e x) ∈ classes := by
    simpa only [classes, Finset.mem_filter, Finset.mem_univ, true_and] using
      s.mem_normal_iff e hclasses H x
  have hcard : Nat.card H = s.unionSize classes := by
    let indices := Finset.univ.filter fun i => s.classOf i ∈ classes
    have hi (x : G) : x ∈ H ↔ e x ∈ indices := by
      simpa only [indices, Finset.mem_filter, Finset.mem_univ, true_and] using hm x
    exact (Nat.card_congr (Equiv.subtypeEquiv e hi)).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl)
  have hdvd : s.unionSize classes ∣ n := by
    rw [← hcard, ← cardG]
    exact H.card_subgroup_dvd_card
  rcases s.unionSize_eq_one_or_eq hn hsizes ((hm 1).mp H.one_mem) hdvd with h1 | hall
  · exact Or.inl (H.eq_bot_of_card_eq (hcard.trans h1))
  · exact Or.inr (H.eq_top_of_card_eq (hcard.trans (hall.trans cardG.symm)))

end ConjugacyClassData

/-- Products of conjugates of each representative, indexed by the target element. -/
structure SimplicityCertificate (n c : ℕ) extends ConjugacyClassData n c where
  expression : Fin c → Fin n → List (Fin n × Bool)

namespace SimplicityCertificate

variable {G : Type*} [Group G] (e : G ≃ Fin n) (s : SimplicityCertificate n c)

/-- The number of elements with the specified class label. -/
abbrev classSize := s.toConjugacyClassData.classSize

private def evaluate (r : Fin c) (w : List (Fin n × Bool)) : G :=
  let g := e.symm (s.representative r)
  (w.map fun a => conjugate (e.symm a.1) (if a.2 then g else g⁻¹)).prod

/-- Check normal generation on the listed generators of the enumerated group. -/
def checkGenerators [DecidableEq G] (generators : List (Fin n)) : Bool :=
  decide (1 < n) && s.toConjugacyClassData.check e &&
    (OpTable.all fun r => generators.all fun i => decide
      (e.symm (s.representative r) ≠ 1 → evaluate e s r (s.expression r i) = e.symm i))

private theorem checkGenerators_iff [DecidableEq G] (generators : List (Fin n)) :
    s.checkGenerators e generators = true ↔
      (1 < n ∧ s.toConjugacyClassData.check e = true) ∧
      (∀ r i, i ∈ generators →
        e.symm (s.representative r) ≠ 1 → evaluate e s r (s.expression r i) = e.symm i) := by
  simp only [checkGenerators, Bool.and_eq_true, OpTable.all_eq_true, List.all_eq_true,
    decide_eq_true_eq]

/-- A checked certificate for any generating list proves simplicity. -/
theorem soundGenerators [DecidableEq G] {generators : List (Fin n)}
    (hgen : Subgroup.closure (e.symm '' {i | i ∈ generators}) = ⊤)
    (h : s.checkGenerators e generators = true) : IsSimpleGroup G := by
  obtain ⟨⟨hn, hcover⟩, hexpr⟩ := (s.checkGenerators_iff e generators).mp h
  refine { toNontrivial := nontrivial_of_enumeration e hn
           eq_bot_or_eq_top_of_normal := fun H _ => ?_ }
  by_cases hb : H = ⊥
  · exact Or.inl hb
  right
  have ht : ¬ ∀ g ∈ H, g = (1 : G) := fun ht => hb ((Subgroup.eq_bot_iff_forall (H := H)).mpr ht)
  push Not at ht
  obtain ⟨g, hg, hg1⟩ := ht
  let r := s.classOf (e g)
  let v := e.symm (s.representative r)
  have hv : v ∈ H := (s.toConjugacyClassData.mem_normal_iff e hcover H g).mp hg
  have hv1 : v ≠ 1 := by
    intro h1
    apply hg1
    have he := ((s.toConjugacyClassData.check_iff e).mp hcover).1 (e g)
    change e.symm (e g) = conjugate (e.symm (s.conjugator (e g))) v at he
    simpa only [Equiv.symm_apply_apply, conjugate, h1, mul_one, mul_inv_cancel] using he
  apply top_le_iff.mp
  rw [← hgen, Subgroup.closure_le]
  rintro _ ⟨i, hi, rfl⟩
  rw [← hexpr r i hi hv1]
  apply H.list_prod_mem
  intro y hy
  obtain ⟨⟨l, b⟩, -, rfl⟩ := List.mem_map.mp hy
  cases b with
  | false => exact (inferInstance : H.Normal).conj_mem v⁻¹ (H.inv_mem hv) (e.symm l)
  | true => exact (inferInstance : H.Normal).conj_mem v hv (e.symm l)

/-- Use the full enumeration when no smaller generating list is supplied. -/
def check [DecidableEq G] : Bool :=
  s.checkGenerators e (List.finRange n)

/-- The full-enumeration check verifies the conjugacy labels. -/
theorem sameClass_iff [DecidableEq G] (h : s.check e = true) (i j : Fin n) :
    s.classOf i = s.classOf j ↔ ∃ a : G, e.symm i = a * e.symm j * a⁻¹ :=
  s.toConjugacyClassData.sameClass_iff e
    ((s.checkGenerators_iff e (List.finRange n)).mp h).1.2 i j

/-- A checked certificate using all the elements proves simplicity. -/
theorem sound [DecidableEq G] (h : s.check e = true) : IsSimpleGroup G := by
  apply s.soundGenerators e _ h
  apply le_antisymm le_top
  intro x _
  apply Subgroup.subset_closure
  exact ⟨e x, List.mem_finRange _, e.symm_apply_apply x⟩

end SimplicityCertificate

/-- The labels of the original generators in an enumeration of the permutation group. -/
def PermGroup.generatorLabels {m : ℕ} {gens : List (Equiv.Perm (Fin m))}
    (e : PermGroup m gens ≃ Fin n) : List (Fin n) :=
  (List.finRange gens.length).map fun i =>
    e ⟨gens.get i, Subgroup.subset_closure (List.get_mem _ _)⟩

/-- The original permutation generators generate the enumerated subgroup. -/
theorem PermGroup.closure_generatorLabels {m : ℕ} {gens : List (Equiv.Perm (Fin m))}
    (e : PermGroup m gens ≃ Fin n) :
    Subgroup.closure (e.symm '' {i | i ∈ generatorLabels e}) = ⊤ := by
  let H := Subgroup.closure (e.symm '' {i | i ∈ generatorLabels e})
  let f := (permutationSubgroup gens).subtype
  have hl : permutationSubgroup gens ≤ H.map f := by
    change Subgroup.closure {g | g ∈ gens} ≤ H.map f
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    let x : PermGroup m gens := ⟨gens.get i, Subgroup.subset_closure (List.get_mem _ _)⟩
    have hx : x ∈ H := Subgroup.subset_closure
      ⟨e x, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, e.symm_apply_apply x⟩
    exact Subgroup.mem_map_of_mem f hx
  exact le_antisymm le_top fun x _ =>
    (Subgroup.mem_map_iff_mem Subtype.val_injective).mp (hl x.property)

/-- A simplicity certificate can use just the defining generators of a permutation group. -/
theorem SimplicityCertificate.soundPermGroup {m : ℕ} {gens : List (Equiv.Perm (Fin m))}
    (e : PermGroup m gens ≃ Fin n) (s : SimplicityCertificate n c)
    (h : s.checkGenerators e (PermGroup.generatorLabels e) = true) :
    IsSimpleGroup (PermGroup m gens) :=
  s.soundGenerators e (PermGroup.closure_generatorLabels e) h

section Iwasawa

open MulAction
open scoped Pointwise commutatorElement

variable {G α : Type*} [Group G] [MulAction G α]

private theorem conj_smul_eq_of_fixes {x : α} {A : Subgroup G}
    (hnormal : ∀ g : G, g • x = x → ∀ a ∈ A, g * a * g⁻¹ ∈ A) {g : G} (hg : g • x = x) :
    MulAut.conj g • A = A := by
  apply le_antisymm
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [MulAut.smul_def, MulAut.conj_apply]
    exact hnormal g hg a ha
  · intro a ha
    have hg' : g⁻¹ • x = x := by rw [inv_smul_eq_iff, hg]
    refine (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨g⁻¹ * a * g⁻¹⁻¹,
      hnormal g⁻¹ hg' a ha, ?_⟩
    rw [MulAut.smul_def, MulAut.conj_apply]
    group

private theorem conj_smul_eq_of_smul_eq {x : α} {A : Subgroup G}
    (hnormal : ∀ g : G, g • x = x → ∀ a ∈ A, g * a * g⁻¹ ∈ A) {g h : G} (he : g • x = h • x) :
    MulAut.conj g • A = MulAut.conj h • A := by
  have hk : (h⁻¹ * g) • x = x := by rw [mul_smul, he, inv_smul_smul]
  calc MulAut.conj g • A = MulAut.conj (h * (h⁻¹ * g)) • A := by rw [mul_inv_cancel_left]
    _ = MulAut.conj h • (MulAut.conj (h⁻¹ * g) • A) := by rw [map_mul, mul_smul]
    _ = MulAut.conj h • A := by rw [conj_smul_eq_of_fixes hnormal hk]

private theorem isMulCommutative_conj_smul (A : Subgroup G) [IsMulCommutative A] (g : G) :
    IsMulCommutative ↥(MulAut.conj g • A) := by
  refine isMulCommutative_iff.mpr fun a b => Subtype.ext ?_
  obtain ⟨a', ha', ha⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp a.property
  obtain ⟨b', hb', hb⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp b.property
  rw [MulAut.smul_def, MulAut.conj_apply] at ha hb
  change (a : G) * b = b * a
  rw [← ha, ← hb]
  have hc : a' * b' = b' * a' := setLike_mul_comm ha' hb'
  calc g * a' * g⁻¹ * (g * b' * g⁻¹) = g * (a' * b') * g⁻¹ := by group
    _ = g * (b' * a') * g⁻¹ := by rw [hc]
    _ = g * b' * g⁻¹ * (g * a' * g⁻¹) := by group

/-- The conjugates of a subgroup normalized by a point stabilizer, indexed by the points of a
transitive action, form an Iwasawa structure when the subgroup is abelian and normally generates
the group. -/
noncomputable def iwasawaStructureOfStabilizer [IsPretransitive G α] (x : α) (A : Subgroup G)
    [IsMulCommutative A] (hnormal : ∀ g : G, g • x = x → ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hgen : Subgroup.normalClosure (A : Set G) = ⊤) : IwasawaStructure G α where
  T y := MulAut.conj (exists_smul_eq G x y).choose • A
  is_comm y := isMulCommutative_conj_smul A _
  is_conj g y := by
    have hy := (exists_smul_eq G x y).choose_spec
    have hgy := (exists_smul_eq G x (g • y)).choose_spec
    rw [conj_smul_eq_of_smul_eq hnormal (h := g * (exists_smul_eq G x y).choose)
      (by rw [hgy, mul_smul, hy]), map_mul, mul_smul]
  is_generator := by
    rw [eq_top_iff, ← hgen, Subgroup.normalClosure, Subgroup.closure_le]
    intro z hz
    obtain ⟨a, ha, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    have hc := (exists_smul_eq G x (c • x)).choose_spec
    apply le_iSup (fun y => MulAut.conj (exists_smul_eq G x y).choose • A) (c • x)
    change c * a * c⁻¹ ∈ MulAut.conj (exists_smul_eq G x (c • x)).choose • A
    rw [conj_smul_eq_of_smul_eq hnormal hc]
    exact (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨a, ha, by
      rw [MulAut.smul_def, MulAut.conj_apply]⟩

/-- Iwasawa's criterion with one point stabilizer: a nontrivial perfect group acting faithfully
and primitively is simple when an abelian subgroup normalized by the stabilizer of a point
normally generates it. -/
theorem isSimpleGroup_of_isPreprimitive [Nontrivial G] [IsPreprimitive G α] [FaithfulSMul G α]
    (hperfect : commutator G = ⊤) (x : α) (A : Subgroup G) [IsMulCommutative A]
    (hnormal : ∀ g : G, g • x = x → ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hgen : Subgroup.normalClosure (A : Set G) = ⊤) : IsSimpleGroup G :=
  IwasawaStructure.isSimpleGroup hperfect (iwasawaStructureOfStabilizer x A hnormal hgen)
    inferInstance

/-- Check that each listed element is the product of its listed commutators. -/
def checkCommutatorWords [DecidableEq G] (words : List (G × List (G × G))) : Bool :=
  words.all fun w => decide ((w.2.map fun p => ⁅p.1, p.2⁆).prod = w.1)

/-- A group generated by products of commutators is perfect. -/
theorem commutator_eq_top_of_checkCommutatorWords [DecidableEq G]
    {words : List (G × List (G × G))}
    (hgen : Subgroup.closure {g | g ∈ words.map Prod.fst} = ⊤)
    (h : checkCommutatorWords words = true) : commutator G = ⊤ := by
  simp only [checkCommutatorWords, List.all_eq_true, decide_eq_true_eq] at h
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro _ hg
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  rw [← h w hw]
  apply Subgroup.list_prod_mem
  intro y hy
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
  rw [commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Check that each listed element is the product of its listed conjugates of the given elements
or of their inverses. -/
def checkConjugateWords [DecidableEq G] (S : List G) (words : List (G × List (G × G × Bool))) :
    Bool :=
  words.all fun w => (w.2.all fun t => decide (t.2.1 ∈ S)) &&
    decide ((w.2.map fun t => t.1 * (if t.2.2 then t.2.1 else t.2.1⁻¹) * t.1⁻¹).prod = w.1)

/-- Elements whose conjugates generate a generating set of the group normally generate it. -/
theorem normalClosure_eq_top_of_checkConjugateWords [DecidableEq G] {S : List G}
    {words : List (G × List (G × G × Bool))}
    (hgen : Subgroup.closure {g | g ∈ words.map Prod.fst} = ⊤)
    (h : checkConjugateWords S words = true) : Subgroup.normalClosure {s | s ∈ S} = ⊤ := by
  simp only [checkConjugateWords, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro _ hg
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  rw [← (h w hw).2]
  apply Subgroup.list_prod_mem
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  have hs : t.2.1 ∈ Subgroup.normalClosure {s | s ∈ S} :=
    Subgroup.subset_normalClosure ((h w hw).1 t ht)
  apply (Subgroup.normalClosure_normal).conj_mem
  split_ifs
  · exact hs
  · exact Subgroup.inv_mem _ hs

/-- Check, over an enumeration of the group, that conjugation by every element fixing the point
maps the listed elements into the list. -/
def checkStabilizerConj {n : ℕ} [DecidableEq G] [DecidableEq α] (e : G ≃ Fin n) (x : α)
    (S : List G) : Bool :=
  (List.finRange n).all fun i =>
    decide (e.symm i • x = x → ∀ s ∈ S, e.symm i * s * (e.symm i)⁻¹ ∈ S)

/-- If conjugation by the stabilizer of a point permutes the listed elements, the stabilizer
normalizes the subgroup they generate. -/
theorem conj_mem_closure_of_checkStabilizerConj {n : ℕ} [DecidableEq G] [DecidableEq α]
    (e : G ≃ Fin n) (x : α) (S : List G) (h : checkStabilizerConj e x S = true) :
    ∀ g : G, g • x = x → ∀ a ∈ Subgroup.closure {s | s ∈ S},
      g * a * g⁻¹ ∈ Subgroup.closure {s | s ∈ S} := by
  simp only [checkStabilizerConj, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  intro g hg a ha
  have hS := h (e g)
  rw [Equiv.symm_apply_apply] at hS
  have hle : Subgroup.closure {s | s ∈ S} ≤
      (Subgroup.closure {s | s ∈ S}).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun s hs => Subgroup.subset_closure (hS hg s hs)
  exact hle ha

/-- The defining permutations, as elements of the permutation group, generate it. -/
theorem PermGroup.closure_generators {m : ℕ} (gens : List (Equiv.Perm (Fin m))) :
    Subgroup.closure {g : PermGroup m gens | (g : Equiv.Perm (Fin m)) ∈ gens} = ⊤ := by
  let H := Subgroup.closure {g : PermGroup m gens | (g : Equiv.Perm (Fin m)) ∈ gens}
  let f := (permutationSubgroup gens).subtype
  have hl : permutationSubgroup gens ≤ H.map f := by
    change Subgroup.closure {g | g ∈ gens} ≤ H.map f
    rw [Subgroup.closure_le]
    intro g hg
    exact Subgroup.mem_map_of_mem f (Subgroup.subset_closure
      (show (⟨g, Subgroup.subset_closure hg⟩ : PermGroup m gens) ∈
        {g : PermGroup m gens | (g : Equiv.Perm (Fin m)) ∈ gens} from hg))
  exact le_antisymm le_top fun x _ =>
    (Subgroup.mem_map_iff_mem Subtype.val_injective).mp (hl x.property)

end Iwasawa

end OpenTanuki.GroupTheory
