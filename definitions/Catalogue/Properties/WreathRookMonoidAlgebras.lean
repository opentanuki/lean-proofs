import Catalogue.WreathRookMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Catalogue.Properties.Support.UnprovedAlgebrasRook

/-! The properties of the wreath rook monoid algebras `F[G ≀ R_n]` that the record O000292 asserts,
and their commutativity, which the record does not state. An element is written as the word of
the pairs `(σ(x), g(x))` for `x = 1, …, n`, with `(0, 1)` outside the domain of `σ`.

* `F[G ≀ R_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid
  algebra of the monoid `G ≀ R_n`.
* `F[G ≀ R_n]` is commutative for `n ≤ 1` when `G` is abelian (`isCommutative`), since
  `G ≀ R_1` consists of the empty map and the labels `1 ↦ 1` with label `g ∈ G`, which multiply
  as in `G`.
* It is not commutative for `n ≥ 2` (`not_isCommutative`), since the maps `1 ↦ 1` and `1 ↦ 2`
  with label `1` compose to the empty map in one order and to `1 ↦ 2` in the other, nor for
  `n ≥ 1` when `G` is not abelian (`not_isCommutative_of_mul_ne`), since the maps `1 ↦ 1` with
  labels `g` and `h` compose to `1 ↦ 1` with the labels `gh` and `hg`.

* `ℂ[G ≀ R_n]` is semisimple (`isSemisimple`), as the record asserts: an element `(σ, g)` acts on
  `Fin n × G` by the partial bijection `(x, h) ↦ (σ(x), g(x) h)` (`wFun`, `wreathRep`), products act
  as composites (`wFun_mul`), elements are determined by their actions (`eq_of_wFun_eq`), and the
  inverse `(σ⁻¹, y ↦ g(σ⁻¹(y))⁻¹)` acts as the inverse partial bijection (`winv`, `wFun_winv`), so
  the theorem on monoids represented faithfully by partial bijections closed under inversion
  (`Catalogue.Properties.UnprovedAlgebras.isSemisimple_monoidAlgebra`) applies. -/

namespace Catalogue

open OpenTanuki Properties

namespace WreathRookMonoidAlgebras

variable {G : Type*} [Group G] [DecidableEq G] {m : ℕ}

/-- `F[G ≀ R_n]` is associative. -/
theorem isAssociative (n : ℕ) (eG : Fin m ≃ G) (F : Type*) [Field F] :
    IsAssociative (WreathRookMonoidAlgebras n eG F) :=
  isAssociative_of_semigroup _

/-- `F[G ≀ R_n]` is unital, with the identity bijection with all labels `1` as its identity. -/
theorem isUnital (n : ℕ) (eG : Fin m ≃ G) (F : Type*) [Field F] :
    Properties.IsUnital (WreathRookMonoidAlgebras n eG F) :=
  isUnital_of_mulOneClass _

/-- The labelled partial map `(v, g) (0, 1) ⋯ (0, 1)` of length `n`, which sends `1` to `v` with
the label `g` and is undefined elsewhere. -/
def labelWord (n v : ℕ) (g : G) : List (ℕ × G) :=
  (v, g) :: List.replicate (n - 1) (0, 1)

/-- For `n ≥ 1` and `1 ≤ v ≤ n`, the labelled partial map `labelWord n v g` lies in `G ≀ R_n`. -/
theorem labelWord_mem {n v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v) (hvn : v ≤ n) (eG : Fin m ≃ G) (g : G) :
    labelWord n v g ∈ (monoid n eG).elems := by
  refine List.mem_filter.2 ⟨mem_words.2 ⟨by simp [labelWord]; omega, fun p hp => ?_⟩, ?_⟩
  · simp only [labelWord, List.mem_cons, List.mem_replicate] at hp
    rcases hp with rfl | ⟨-, rfl⟩
    · exact mem_letters.2 (Or.inr (List.mem_map.2 ⟨v - 1, List.mem_range.2 (by omega), by omega⟩))
    · exact mem_letters.2 (Or.inl rfl)
  · have h : (labelWord n v g).map Prod.fst = pointWord n v := by simp [labelWord, pointWord]
    rw [IsInjective, h, filter_pointWord n (by omega)]
    exact decide_eq_true (List.nodup_singleton v)

/-- `F[G ≀ R_n]` is commutative for `n ≤ 1` when the elements of `G` commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (eG : Fin m ≃ G) (hG : ∀ a b : G, a * b = b * a)
    (F : Type*) [Field F] : IsCommutative (WreathRookMonoidAlgebras n eG F) := by
  refine ListMonoid.isCommutative_of_comm _ fun f hf g hg => ?_
  simp only [monoid, List.mem_filter, mem_words] at hf hg
  obtain ⟨⟨hfl, hfp⟩, -⟩ := hf
  obtain ⟨⟨hgl, hgp⟩, -⟩ := hg
  show mul f g = mul g f
  interval_cases n
  · rw [List.length_eq_zero_iff.1 hfl, List.length_eq_zero_iff.1 hgl]
  · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hfl
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hgl
    have key : ∀ r ∈ letters 1 eG, r = (0, 1) ∨ r.1 = 1 := fun r hr => by
      rcases mem_letters.1 hr with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [pid] using h)
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    rcases key _ (hfp _ (List.mem_singleton_self _)) with hp | hp <;>
      rcases key _ (hgp _ (List.mem_singleton_self _)) with hq | hq <;>
      simp only [Prod.mk.injEq] at hp hq
    · rw [hp.1, hp.2, hq.1, hq.2]
    · simp [mul, act, hp.1, hp.2, hq]
    · simp [mul, act, hp, hq.1, hq.2]
    · simp [mul, act, hp, hq, hG]

/-- `F[G ≀ R_n]` is not commutative for `n ≥ 2`: the maps `1 ↦ 1` and `1 ↦ 2` with label `1` do
not commute. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (eG : Fin m ≃ G) (F : Type*) [Field F] :
    ¬IsCommutative (WreathRookMonoidAlgebras n eG F) := by
  refine ListMonoid.not_isCommutative _ (labelWord_mem (by omega) le_rfl (by omega) eG 1)
    (labelWord_mem (by omega) (by omega) hn eG 1) fun h => ?_
  have h' := congrArg List.head? h
  have hr : (List.replicate (n - 1) ((0 : ℕ), (1 : G)))[0]?.getD (0, 1) = (0, 1) := by
    rw [List.getElem?_replicate]
    split <;> rfl
  simp [monoid, mul, act, labelWord, hr] at h'

/-- `F[G ≀ R_n]` is not commutative for `n ≥ 1` when two elements `g, h ∈ G` do not commute: the
maps `1 ↦ 1` with labels `g` and `h` compose to `1 ↦ 1` with the labels `gh` and `hg`. -/
theorem not_isCommutative_of_mul_ne {n : ℕ} (hn : 1 ≤ n) (eG : Fin m ≃ G) {g h : G}
    (hgh : g * h ≠ h * g) (F : Type*) [Field F] :
    ¬IsCommutative (WreathRookMonoidAlgebras n eG F) := by
  refine ListMonoid.not_isCommutative _ (labelWord_mem hn le_rfl hn eG g)
    (labelWord_mem hn le_rfl hn eG h) fun h' => hgh ?_
  have h'' := congrArg List.head? h'
  simpa [monoid, mul, act, labelWord] using h''

section Semisimple

open Properties.UnprovedAlgebras

variable {G : Type*} [Group G] {n m : ℕ} {eG : Fin m ≃ G}

/-- The partial map of `Fin n × G` of a word of `G ≀ R_n`: `(x, h) ↦ (σ(x) - 1, g(x) h)`, defined
where `σ(x) ≠ 0`, for the entry `(σ(x), g(x))` at the position `x`. -/
def wFun (n : ℕ) (f : List (ℕ × G)) (p : Fin n × G) : Option (Fin n × G) :=
  (valFin n (f.getD p.1 (0, 1)).1).map fun y => (y, (f.getD p.1 (0, 1)).2 * p.2)

/-- The facts about an element of `G ≀ R_n` that the proofs use. -/
structure IsElem (n : ℕ) (eG : Fin m ≃ G) (f : List (ℕ × G)) : Prop where
  length : f.length = n
  letter : ∀ q ∈ f, q ∈ letters n eG
  inj : ((f.map Prod.fst).filter (· ≠ 0)).Nodup

theorem isElem_of_mem [DecidableEq G] {f : List (ℕ × G)} (hf : f ∈ (monoid n eG).elems) : IsElem n eG f := by
  simp only [monoid, List.mem_filter, mem_words, IsInjective, decide_eq_true_eq] at hf
  exact ⟨hf.1.1, hf.1.2, hf.2⟩

theorem mem_of_isElem [DecidableEq G] {f : List (ℕ × G)} (hf : IsElem n eG f) : f ∈ (monoid n eG).elems := by
  simp only [monoid, List.mem_filter, mem_words, IsInjective, decide_eq_true_eq]
  exact ⟨⟨hf.length, hf.letter⟩, hf.inj⟩

/-- The first component of an entry of a word over the letters is at most `n`, and it is `0`
only for the undefined letter. -/
theorem getD_letter {f : List (ℕ × G)} (hf : IsElem n eG f) (x : ℕ) :
    f.getD x (0, 1) ∈ letters n eG := by
  rw [List.getD_eq_getElem?_getD]
  cases h : f[x]? with
  | none => exact mem_letters.mpr (Or.inl rfl)
  | some q => exact hf.letter q (List.mem_of_getElem? h)

theorem fst_le_of_mem_letters {p : ℕ × G} (hp : p ∈ letters n eG) : p.1 ≤ n := by
  rcases mem_letters.mp hp with h | h
  · rw [h]; exact Nat.zero_le _
  · simp only [pid, List.mem_map, List.mem_range] at h
    omega

/-- The first components of a word, read with the default `0`. -/
theorem getD_map_fst (f : List (ℕ × G)) (x : ℕ) :
    (f.map Prod.fst).getD x 0 = (f.getD x (0, 1)).1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases f[x]? <;> rfl

/-- The partial map of an element is injective. -/
theorem wFun_inj {f : List (ℕ × G)} (hf : IsElem n eG f) (a a' b : Fin n × G)
    (ha : wFun n f a = some b) (ha' : wFun n f a' = some b) : a = a' := by
  obtain ⟨x, h⟩ := a
  obtain ⟨x', h'⟩ := a'
  simp only [wFun, Option.map_eq_some_iff] at ha ha'
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨y', hy', hyy⟩ := ha'
  rw [Prod.mk.injEq] at hyy
  obtain ⟨rfl, hg⟩ := hyy
  rw [valFin_eq_some_iff] at hy hy'
  have hx : x = x' := by
    by_contra hne
    have hne' : (x : ℕ) ≠ x' := fun h => hne (Fin.ext h)
    have e : (f.map Prod.fst).getD x 0 = (f.map Prod.fst).getD x' 0 := by
      rw [getD_map_fst, getD_map_fst, hy, hy']
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact getD_rel_of_pairwise (R := (· ≠ ·)) (List.nodup_iff_pairwise_ne.mp hf.inj) hlt
        (by rw [getD_map_fst]; omega) (by rw [getD_map_fst]; omega) e
    · exact getD_rel_of_pairwise (R := (· ≠ ·)) (List.nodup_iff_pairwise_ne.mp hf.inj) hlt
        (by rw [getD_map_fst]; omega) (by rw [getD_map_fst]; omega) e.symm
  subst hx
  rw [mul_left_cancel hg]

/-- The partial map of a product is the composite of the partial maps, first the right factor. -/
theorem wFun_mul {f g : List (ℕ × G)} (hg : IsElem n eG g) (p : Fin n × G) :
    wFun n (mul f g) p = (wFun n g p).bind (wFun n f) := by
  obtain ⟨x, h⟩ := p
  have hq := getD_letter hg x
  have hqn := fst_le_of_mem_letters hq
  simp only [wFun, mul]
  rw [getD_map_act]
  set q := g.getD x (0, 1)
  by_cases hq0 : q.1 = 0
  · have : valFin n q.1 = none := valFin_eq_none_iff.mpr (Or.inl hq0)
    rw [this]
    simp [act, hq0, valFin_eq_none_iff]
  · have hv : valFin n q.1 = some ⟨q.1 - 1, by omega⟩ := valFin_eq_some_iff.mpr (by simp only; omega)
    rw [hv, Option.map_some, Option.bind_some, act_of_ne f hq0]
    simp only [wFun]
    by_cases hr : (f.getD (q.1 - 1) (0, 1)).1 = 0
    · rw [ite_eq_left hr, hr]
      have : valFin n 0 = none := valFin_eq_none_iff.mpr (Or.inl rfl)
      rw [this]
      rfl
    · rw [ite_eq_right hr]
      simp only [_root_.mul_assoc]

/-- The identity word acts as the identity. -/
theorem wFun_one (p : Fin n × G) : wFun n ((pid n).map fun v => (v, (1 : G))) p = some p := by
  obtain ⟨x, h⟩ := p
  have hget : ((pid n).map fun v => (v, (1 : G))).getD x (0, 1) = ((x : ℕ) + 1, 1) := by
    have hlen : (x : ℕ) < ((pid n).map fun v => (v, (1 : G))).length := by simp [pid]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp [pid]
  simp only [wFun, hget, one_mul]
  rw [valFin_eq_some_iff.mpr rfl]
  rfl

/-- Elements are determined by their partial maps. -/
theorem eq_of_wFun_eq {f g : List (ℕ × G)} (hf : IsElem n eG f) (hg : IsElem n eG g)
    (h : wFun n f = wFun n g) : f = g := by
  apply List.ext_getElem (by rw [hf.length, hg.length])
  intro i h₁ h₂
  have hi : i < n := by rw [← hf.length]; exact h₁
  have e := congrFun h (⟨i, hi⟩, 1)
  have ef : f.getD i (0, 1) = f[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]; rfl
  have eg : g.getD i (0, 1) = g[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]; rfl
  have lf := getD_letter hf i
  have lg := getD_letter hg i
  simp only [wFun, ef, eg, mul_one] at e
  rw [ef] at lf
  rw [eg] at lg
  have bf := fst_le_of_mem_letters lf
  have bg := fst_le_of_mem_letters lg
  cases hv : valFin n g[i].1 with
  | none =>
    rw [hv, Option.map_none, Option.map_eq_none_iff, valFin_eq_none_iff] at e
    rw [valFin_eq_none_iff] at hv
    rw [eq_of_mem_letters lf (by omega), eq_of_mem_letters lg (by omega)]
  | some y =>
    rw [hv, Option.map_some, Option.map_eq_some_iff] at e
    obtain ⟨y', hy', hyy⟩ := e
    rw [Prod.mk.injEq] at hyy
    obtain ⟨rfl, h2⟩ := hyy
    rw [valFin_eq_some_iff] at hv hy'
    exact Prod.ext (by omega) h2

open Classical in
/-- The entry at `y` of the inverse of an element: `(x + 1, g(x)⁻¹)` for the `x` with
`σ(x) = y + 1`, and the undefined letter when there is none. -/
noncomputable def winvVal (n : ℕ) (f : List (ℕ × G)) (y : Fin n) : ℕ × G :=
  if h : ∃ x : Fin n, (f.getD x (0, 1)).1 = y.1 + 1 then
    let x : Fin n := Classical.choose h
    (x.val + 1, (f.getD x (0, 1)).2⁻¹)
  else (0, 1)

/-- The inverse of an element of `G ≀ R_n`, written as a word. -/
noncomputable def winv (n : ℕ) (f : List (ℕ × G)) : List (ℕ × G) := List.ofFn (winvVal n f)

theorem getD_winv (f : List (ℕ × G)) (y : Fin n) : (winv n f).getD y (0, 1) = winvVal n f y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [winv])]
  simp [winv]

/-- The position `x` with `σ(x) = y + 1` is unique. -/
theorem pos_unique {f : List (ℕ × G)} (hf : IsElem n eG f) {x x' : Fin n} {v : ℕ}
    (hx : (f.getD x (0, 1)).1 = v) (hx' : (f.getD x' (0, 1)).1 = v) (hv : v ≠ 0) : x = x' := by
  by_contra hne
  have hne' : (x : ℕ) ≠ x' := fun h => hne (Fin.ext h)
  have e : (f.map Prod.fst).getD x 0 = (f.map Prod.fst).getD x' 0 := by
    rw [getD_map_fst, getD_map_fst, hx, hx']
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact getD_rel_of_pairwise (R := (· ≠ ·)) (List.nodup_iff_pairwise_ne.mp hf.inj) hlt
      (by rw [getD_map_fst]; omega) (by rw [getD_map_fst]; omega) e
  · exact getD_rel_of_pairwise (R := (· ≠ ·)) (List.nodup_iff_pairwise_ne.mp hf.inj) hlt
      (by rw [getD_map_fst]; omega) (by rw [getD_map_fst]; omega) e.symm

/-- The partial map of a word sends `(x, k)` to `(y, h)` exactly when `σ(x) = y + 1` and
`g(x) k = h`. -/
theorem wFun_eq_some_iff (f : List (ℕ × G)) (x y : Fin n) (k h : G) :
    wFun n f (x, k) = some (y, h) ↔ (f.getD x (0, 1)).1 = y.1 + 1 ∧ (f.getD x (0, 1)).2 * k = h := by
  simp only [wFun, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩
    exact ⟨valFin_eq_some_iff.mp ha, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨y, valFin_eq_some_iff.mpr h1, rfl, h2⟩

/-- The inverse word acts as the inverse partial bijection. -/
theorem wFun_winv {f : List (ℕ × G)} (hf : IsElem n eG f) (p q : Fin n × G) :
    wFun n (winv n f) p = some q ↔ wFun n f q = some p := by
  classical
  obtain ⟨y, h⟩ := p
  obtain ⟨x, k⟩ := q
  rw [wFun_eq_some_iff, wFun_eq_some_iff, getD_winv, winvVal]
  by_cases hex : ∃ x : Fin n, (f.getD x (0, 1)).1 = y.1 + 1
  · rw [dite_eq_left hex]
    have hx₀ := Classical.choose_spec hex
    set x₀ := Classical.choose hex
    simp only
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x₀ = x := Fin.ext (by omega)
      subst hx
      refine ⟨hx₀, ?_⟩
      rw [← h2, ← _root_.mul_assoc, mul_inv_cancel, one_mul]
    · rintro ⟨h1, h2⟩
      have hx : x = x₀ := pos_unique hf h1 hx₀ (by omega)
      subst hx
      refine ⟨rfl, ?_⟩
      rw [← h2, ← _root_.mul_assoc, inv_mul_cancel, one_mul]
  · rw [dite_eq_right hex]
    simp only [Nat.zero_ne_add_one, false_and, false_iff, not_and]
    intro h1
    exact absurd ⟨x, h1⟩ hex

/-- The inverse word is an element of `G ≀ R_n`. -/
theorem isElem_winv (f : List (ℕ × G)) : IsElem n eG (winv n f) where
  length := by simp [winv]
  letter q hq := by
    classical
    simp only [winv, List.mem_ofFn] at hq
    obtain ⟨y, rfl⟩ := hq
    unfold winvVal
    split_ifs with hex
    · refine mem_letters.mpr (Or.inr ?_)
      simp only [pid, List.mem_map, List.mem_range]
      exact ⟨_, (Classical.choose hex).2, rfl⟩
    · exact mem_letters.mpr (Or.inl rfl)
  inj := by
    classical
    rw [List.nodup_iff_pairwise_ne]
    refine pairwise_filter_of_getD fun i j hij hj hi0 hj0 heq => ?_
    have hlen : (winv n f).length = n := by simp [winv]
    rw [List.length_map, hlen] at hj
    rw [getD_map_fst, getD_winv f ⟨i, by omega⟩] at hi0 heq
    rw [getD_map_fst, getD_winv f ⟨j, hj⟩] at hj0 heq
    unfold winvVal at hi0 hj0 heq
    split_ifs at hi0 hj0 heq with h1 h2
    · simp only at heq
      have hx : Classical.choose h1 = Classical.choose h2 := Fin.ext (by omega)
      have s1 := Classical.choose_spec h1
      have s2 := Classical.choose_spec h2
      rw [hx, s2] at s1
      simp only at s1
      omega
    all_goals simp at hi0 hj0

variable [DecidableEq G]

/-- The representation of `G ≀ R_n` by partial bijections of `Fin n × G`. -/
noncomputable def wreathRep (n : ℕ) (eG : Fin m ≃ G) :
    (monoid n eG).Carrier → PEquiv (Fin n × G) (Fin n × G) :=
  fun s => pequivOfInjective (wFun n s.1) (wFun_inj (isElem_of_mem s.2))

/-- The representation of `G ≀ R_n` by partial bijections of `Fin n × G` is faithful and closed
under inversion. -/
theorem isInverseRep_wreathRep (n : ℕ) (eG : Fin m ≃ G) : IsInverseRep (wreathRep n eG) where
  map_one := by
    ext p q
    simp only [wreathRep, pequivOfInjective_apply, PEquiv.refl_apply]
    rw [show ((1 : (monoid n eG).Carrier).1) = (pid n).map fun v => (v, (1 : G)) from rfl,
      wFun_one]
  map_mul s t := by
    ext p q
    simp only [wreathRep, pequivOfInjective_apply, pequiv_trans_apply]
    rw [ListMonoid.mul_val, show (monoid n eG).mul = mul from rfl,
      wFun_mul (isElem_of_mem t.2)]
    rfl
  injective s t hst := by
    have h := congrArg (fun e : PEquiv (Fin n × G) (Fin n × G) =>
      (e : Fin n × G → Option (Fin n × G))) hst
    simp only [wreathRep, pequivOfInjective] at h
    exact Subtype.ext (eq_of_wFun_eq (isElem_of_mem s.2) (isElem_of_mem t.2) h)
  exists_inv s := by
    refine ⟨⟨winv n s.1, mem_of_isElem (isElem_winv _)⟩, ?_⟩
    ext p q
    simp only [wreathRep, pequivOfInjective_apply]
    rw [wFun_winv (isElem_of_mem s.2), ← PEquiv.eq_some_iff]
    rfl

open scoped ComplexOrder in
/-- The complex wreath rook monoid algebra `ℂ[G ≀ R_n]` is semisimple, for every finite group `G`
and every `n`. -/
theorem isSemisimple (n : ℕ) (eG : Fin m ≃ G) :
    IsSemisimple (WreathRookMonoidAlgebras n eG ℂ) :=
  haveI : Fintype G := Fintype.ofEquiv _ eG
  isSemisimple_monoidAlgebra (isInverseRep_wreathRep n eG)

end Semisimple

end WreathRookMonoidAlgebras

end Catalogue
