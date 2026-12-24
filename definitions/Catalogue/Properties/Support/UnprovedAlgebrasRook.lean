import Catalogue.Support.Combinatorial
import Catalogue.Properties.Support.UnprovedAlgebrasInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic

/-! Partial bijections written as words, as representations of the monoids of partial maps of the
catalogue, for the partition `unproved-algebras`.

A word `f` of length `n` over `0, …, n` whose nonzero entries are distinct is the partial bijection
`x ↦ f(x) - 1` of `Fin n`, defined where `f(x) ≠ 0` (`wordFun`, `wordPEquiv`). Composition of words
`pmul f g` becomes composition of partial bijections, first `g` (`wordFun_pmul`), the identity word
becomes the identity, and words are determined by their partial bijections. The inverse partial
bijection is the partial bijection of the word `invWord n f`. So a monoid `partialMaps n P` of
injective words whose condition `P` holds for the inverse words is represented faithfully by partial
bijections closed under inversion (`isInverseRep_partialMaps`), and its algebra over `ℂ` is
semisimple (`isSemisimple_partialMaps`). -/

namespace Catalogue.Properties.UnprovedAlgebras

open OpenTanuki Properties Finset

/-- A partial bijection from a partial function that is injective where it is defined. -/
noncomputable def pequivOfInjective {α β : Type*} (φ : α → Option β)
    (hφ : ∀ a a' b, φ a = some b → φ a' = some b → a = a') : PEquiv α β where
  toFun := φ
  invFun b := by
    classical
    exact if h : ∃ a, φ a = some b then some (Classical.choose h) else none
  inv a b := by
    classical
    show (if h : ∃ a, φ a = some b then some (Classical.choose h) else none) = some a ↔ φ a = some b
    constructor
    · intro h
      split_ifs at h with hex
      · rw [← Option.some_inj.mp h]
        exact Classical.choose_spec hex
    · intro h
      have hex : ∃ a, φ a = some b := ⟨a, h⟩
      rw [dite_eq_left hex, hφ _ _ _ (Classical.choose_spec hex) h]

@[simp] theorem pequivOfInjective_apply {α β : Type*} (φ : α → Option β) (hφ) (a : α) :
    pequivOfInjective φ hφ a = φ a := rfl

variable {n : ℕ}

/-- The point `v - 1` of `Fin n` for `1 ≤ v ≤ n`, and nothing otherwise. -/
def valFin (n v : ℕ) : Option (Fin n) :=
  if h : v = 0 ∨ n < v then none else some ⟨v - 1, by omega⟩

theorem valFin_eq_some_iff {v : ℕ} {y : Fin n} : valFin n v = some y ↔ v = y.1 + 1 := by
  unfold valFin
  split_ifs with h
  · simp only [false_iff]
    omega
  · rw [Option.some_inj, Fin.ext_iff]
    simp only
    omega

theorem valFin_eq_none_iff {v : ℕ} : valFin n v = none ↔ v = 0 ∨ n < v := by
  unfold valFin
  split_ifs with h <;> simp [h]

theorem valFin_inj {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : valFin n a = valFin n b) : a = b := by
  cases hv : valFin n b with
  | none =>
    rw [hv, valFin_eq_none_iff] at h
    rw [valFin_eq_none_iff] at hv
    omega
  | some y =>
    rw [hv, valFin_eq_some_iff] at h
    rw [valFin_eq_some_iff] at hv
    omega

/-- The partial map of `Fin n` of a word: `x ↦ f(x) - 1`, defined where `1 ≤ f(x) ≤ n`. -/
def wordFun (n : ℕ) (f : List ℕ) (x : Fin n) : Option (Fin n) := valFin n (f.getD x 0)

/-- A word whose nonzero entries are distinct. -/
def IsInjWord (f : List ℕ) : Prop := (f.filter (· ≠ 0)).Nodup

/-- An injective word has an injective partial map. -/
theorem wordFun_inj {f : List ℕ} (hf : IsInjWord f) (a a' b : Fin n) (ha : wordFun n f a = some b)
    (ha' : wordFun n f a' = some b) : a = a' := by
  rw [wordFun, valFin_eq_some_iff] at ha ha'
  have e : f.getD a 0 = f.getD a' 0 := ha.trans ha'.symm
  by_contra hne
  have hne' : (a : ℕ) ≠ a' := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact getD_rel_of_pairwise (R := (· ≠ ·)) (List.nodup_iff_pairwise_ne.mp hf) hlt
      (by omega) (by omega) e
  · exact getD_rel_of_pairwise (R := (· ≠ ·)) (List.nodup_iff_pairwise_ne.mp hf) hlt
      (by omega) (by omega) e.symm

/-- The partial bijection of an injective word. -/
noncomputable def wordPEquiv (n : ℕ) (f : List ℕ) (hf : IsInjWord f) : PEquiv (Fin n) (Fin n) :=
  pequivOfInjective (wordFun n f) (wordFun_inj hf)

@[simp] theorem wordPEquiv_apply {f : List ℕ} (hf : IsInjWord f) (x : Fin n) :
    wordPEquiv n f hf x = wordFun n f x := rfl

/-- An entry of a word with entries at most `n` is at most `n`. -/
theorem getD_le {f : List ℕ} (hf : ∀ v ∈ f, v ≤ n) (x : ℕ) : f.getD x 0 ≤ n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : f[x]? with
  | none => simp
  | some v => exact hf v (List.mem_of_getElem? h)

/-- A composite of words has the composite partial map, first the right factor. -/
theorem wordFun_pmul {f g : List ℕ} (hg : ∀ v ∈ g, v ≤ n) (x : Fin n) :
    wordFun n (pmul f g) x = (wordFun n g x).bind (wordFun n f) := by
  have hgx := getD_le hg x
  rw [wordFun, getD_pmul]
  by_cases h0 : g.getD x 0 = 0
  · have : wordFun n g x = none := valFin_eq_none_iff.mpr (Or.inl h0)
    rw [this, ite_eq_left h0]
    rfl
  · have hw : wordFun n g x = some ⟨g.getD x 0 - 1, by omega⟩ :=
      valFin_eq_some_iff.mpr (by simp only; omega)
    rw [hw, Option.bind_some, ite_eq_right h0]
    rfl

/-- The identity word has the identity partial map. -/
theorem wordFun_pid (x : Fin n) : wordFun n (pid n) x = some x := by
  rw [wordFun, getD_pid x.2, valFin_eq_some_iff]

/-- Words of length `n` with entries at most `n` are determined by their partial maps. -/
theorem eq_of_wordFun_eq {f g : List ℕ} (hf : f.length = n) (hg : g.length = n)
    (hf' : ∀ v ∈ f, v ≤ n) (hg' : ∀ v ∈ g, v ≤ n) (h : wordFun n f = wordFun n g) : f = g := by
  apply List.ext_getElem (by rw [hf, hg])
  intro i h₁ h₂
  have hi : i < n := by omega
  have := congrFun h ⟨i, hi⟩
  have ef : f.getD i 0 = f[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]; rfl
  have eg : g.getD i 0 = g[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]; rfl
  have key := valFin_inj (getD_le hf' i) (getD_le hg' i) this
  rw [ef, eg] at key
  exact key

/-- The entry at `y` of the inverse word of `f`: `x + 1` for the `x` with `f(x) = y + 1`, and `0`
when there is none. -/
noncomputable def invVal (n : ℕ) (f : List ℕ) (y : Fin n) : ℕ := by
  classical
  exact if h : ∃ x : Fin n, wordFun n f x = some y then (Classical.choose h).val + 1 else 0

/-- The word of the inverse of the partial map of a word. -/
noncomputable def invWord (n : ℕ) (f : List ℕ) : List ℕ := List.ofFn (invVal n f)

theorem length_invWord (f : List ℕ) : (invWord n f).length = n := by
  simp [invWord]

theorem invVal_le (f : List ℕ) (y : Fin n) : invVal n f y ≤ n := by
  classical
  unfold invVal
  split_ifs with h
  · exact (Classical.choose h).2
  · exact Nat.zero_le _

theorem le_of_mem_invWord {f : List ℕ} {v : ℕ} (hv : v ∈ invWord n f) : v ≤ n := by
  simp only [invWord, List.mem_ofFn] at hv
  obtain ⟨y, rfl⟩ := hv
  exact invVal_le f y

/-- The entry of the inverse word at a position `y < n`. -/
theorem getD_invWord (f : List ℕ) (y : Fin n) : (invWord n f).getD y 0 = invVal n f y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_invWord]; exact y.2)]
  simp [invWord]

/-- For an injective word, `invVal` is `x + 1` exactly at the image `y` of `x`. -/
theorem invVal_eq_succ_iff {f : List ℕ} (hf : IsInjWord f) (x y : Fin n) :
    invVal n f y = x.1 + 1 ↔ wordFun n f x = some y := by
  classical
  unfold invVal
  constructor
  · intro h
    split_ifs at h with hex
    · have hx : Classical.choose hex = x := Fin.ext (by omega)
      rw [← hx]
      exact Classical.choose_spec hex
  · intro h
    have hex : ∃ x : Fin n, wordFun n f x = some y := ⟨x, h⟩
    rw [dite_eq_left hex, wordFun_inj hf _ _ _ (Classical.choose_spec hex) h]

/-- `invVal` is `0` outside the image. -/
theorem invVal_eq_zero_iff (f : List ℕ) (y : Fin n) :
    invVal n f y = 0 ↔ ¬ ∃ x, wordFun n f x = some y := by
  classical
  unfold invVal
  split_ifs with h <;> simp [h]

/-- The inverse word has the inverse partial map. -/
theorem wordFun_invWord {f : List ℕ} (hf : IsInjWord f) (y : Fin n) :
    wordFun n (invWord n f) y = (wordPEquiv n f hf).symm y := by
  rw [wordFun, getD_invWord]
  by_cases h : ∃ x : Fin n, wordFun n f x = some y
  · obtain ⟨x, hx⟩ := h
    rw [(invVal_eq_succ_iff hf x y).mpr hx]
    have : valFin n (x.1 + 1) = some x := valFin_eq_some_iff.mpr rfl
    rw [this]
    symm
    rw [PEquiv.eq_some_iff]
    exact hx
  · rw [(invVal_eq_zero_iff f y).mpr h]
    have : valFin n 0 = none := valFin_eq_none_iff.mpr (Or.inl rfl)
    rw [this]
    symm
    rw [Option.eq_none_iff_forall_not_mem]
    intro x hx
    exact h ⟨x, (PEquiv.mem_iff_mem _).mp hx⟩

/-- A word whose nonzero entries satisfy `R` pairwise in order, read at positions. -/
theorem pairwise_filter_of_getD {R : ℕ → ℕ → Prop} {f : List ℕ}
    (h : ∀ i j, i < j → j < f.length → f.getD i 0 ≠ 0 → f.getD j 0 ≠ 0 → R (f.getD i 0) (f.getD j 0)) :
    (f.filter (· ≠ 0)).Pairwise R := by
  rw [List.pairwise_filter, List.pairwise_iff_getElem]
  intro i j hi hj hij hfi hfj
  have := h i j hij hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at this
  exact this (by simpa using hfi) (by simpa using hfj)

/-- The inverse word of an injective word is injective. -/
theorem isInjWord_invWord {f : List ℕ} (hf : IsInjWord f) : IsInjWord (invWord n f) := by
  unfold IsInjWord
  rw [List.nodup_iff_pairwise_ne]
  refine pairwise_filter_of_getD fun i j hij hj hi0 hj0 heq => ?_
  rw [length_invWord] at hj
  rw [getD_invWord f ⟨i, by omega⟩] at hi0 heq
  rw [getD_invWord f ⟨j, hj⟩] at hj0 heq
  set yi : Fin n := ⟨i, by omega⟩
  have hle := invVal_le (n := n) f yi
  obtain ⟨x, hx⟩ : ∃ x : Fin n, invVal n f yi = x.1 + 1 :=
    ⟨⟨invVal n f yi - 1, by omega⟩, by simp only; omega⟩
  have h1 := (invVal_eq_succ_iff hf x _).mp hx
  have h2 := (invVal_eq_succ_iff hf x _).mp (heq ▸ hx)
  rw [h1] at h2
  have := congrArg Fin.val (Option.some_inj.mp h2)
  simp only [yi] at this
  omega

/-- A nonzero entry of the inverse word is `x + 1` for the position `x` where the word takes the
value `y + 1`. -/
theorem exists_of_invVal_ne_zero {f : List ℕ} (hf : IsInjWord f) (y : Fin n)
    (h : invVal n f y ≠ 0) : ∃ x : Fin n, invVal n f y = x.1 + 1 ∧ f.getD x 0 = y.1 + 1 := by
  have hle := invVal_le f y
  refine ⟨⟨invVal n f y - 1, by omega⟩, by simp only; omega, ?_⟩
  have := (invVal_eq_succ_iff hf ⟨invVal n f y - 1, by omega⟩ y).mp (by simp only; omega)
  rwa [wordFun, valFin_eq_some_iff] at this

section PartialMaps

variable {P : List ℕ → Bool} {hone : P (pid n) = true}
  {hmul : ∀ f g : List ℕ, f.length = n → (∀ v ∈ f, v ≤ n) → g.length = n →
    (∀ v ∈ g, v ≤ n) → P f = true → P g = true → P (pmul f g) = true}

/-- The elements of a monoid given by a list, as a finite type. -/
noncomputable instance {α : Type*} [DecidableEq α] (L : ListMonoid α) : Fintype L.Carrier :=
  Fintype.ofEquiv _ L.equivFin.symm

/-- The representation of a monoid of injective partial maps by partial bijections of `Fin n`. -/
noncomputable def partialMapsRep
    (hinj : ∀ f : List ℕ, f.length = n → (∀ v ∈ f, v ≤ n) → P f = true → IsInjWord f) :
    (ListMonoid.partialMaps n P hone hmul).Carrier → PEquiv (Fin n) (Fin n) :=
  fun s => wordPEquiv n s.1 (hinj _ (ListMonoid.mem_partialMaps.mp s.2).1
    (ListMonoid.mem_partialMaps.mp s.2).2.1 (ListMonoid.mem_partialMaps.mp s.2).2.2)

/-- A monoid of injective partial maps whose condition holds for the inverse words is represented
faithfully by partial bijections closed under inversion. -/
theorem isInverseRep_partialMaps
    (hinj : ∀ f : List ℕ, f.length = n → (∀ v ∈ f, v ≤ n) → P f = true → IsInjWord f)
    (hinv : ∀ f : List ℕ, f.length = n → (∀ v ∈ f, v ≤ n) → P f = true →
      P (invWord n f) = true) :
    IsInverseRep (partialMapsRep (hone := hone) (hmul := hmul) hinj) where
  map_one := by
    ext x b
    simp only [partialMapsRep, wordPEquiv_apply, PEquiv.refl_apply]
    rw [show ((1 : (ListMonoid.partialMaps n P hone hmul).Carrier).1) = pid n from rfl,
      wordFun_pid]
  map_mul s t := by
    ext x b
    simp only [partialMapsRep, wordPEquiv_apply, pequiv_trans_apply]
    rw [ListMonoid.mul_val, show (ListMonoid.partialMaps n P hone hmul).mul = pmul from rfl,
      wordFun_pmul (ListMonoid.mem_partialMaps.mp t.2).2.1]
    rfl
  injective s t hst := by
    have h := congrArg (fun e : PEquiv (Fin n) (Fin n) => (e : Fin n → Option (Fin n))) hst
    simp only [partialMapsRep, wordPEquiv, pequivOfInjective] at h
    have hs := ListMonoid.mem_partialMaps.mp s.2
    have ht := ListMonoid.mem_partialMaps.mp t.2
    exact Subtype.ext (eq_of_wordFun_eq hs.1 ht.1 hs.2.1 ht.2.1 h)
  exists_inv s := by
    have hs := ListMonoid.mem_partialMaps.mp s.2
    refine ⟨⟨invWord n s.1, ListMonoid.mem_partialMaps.mpr ⟨length_invWord _,
      fun v hv => le_of_mem_invWord hv, hinv _ hs.1 hs.2.1 hs.2.2⟩⟩, ?_⟩
    ext y b
    simp only [partialMapsRep, wordPEquiv_apply]
    rw [wordFun_invWord]

open scoped ComplexOrder in
/-- The complex algebra of a monoid of injective partial maps whose condition holds for the inverse
words is semisimple. -/
theorem isSemisimple_partialMaps
    (hinj : ∀ f : List ℕ, f.length = n → (∀ v ∈ f, v ≤ n) → P f = true → IsInjWord f)
    (hinv : ∀ f : List ℕ, f.length = n → (∀ v ∈ f, v ≤ n) → P f = true →
      P (invWord n f) = true) :
    IsSemisimple (MonoidAlgebra ℂ (ListMonoid.partialMaps n P hone hmul).Carrier) :=
  isSemisimple_monoidAlgebra (isInverseRep_partialMaps hinj hinv)

end PartialMaps

end Catalogue.Properties.UnprovedAlgebras
