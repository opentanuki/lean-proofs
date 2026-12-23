import Catalogue.Support.Combinatorial

/-! The wreath rook monoid algebras and their maps: O000292 (Wreath rook monoid algebras), M000542
(Multiplication of the wreath rook monoid algebras), M000883 (Wreath rook monoid algebra squaring),
M000884 (Wreath rook monoid algebra commutator), and M000916 (Wreath rook monoid algebra
anti-involution).

A finite group `G` is given with an enumeration `eG : Fin m ≃ G` of its elements. An element
`(σ, g)` of `G ≀ R_n` is written as the word of length `n` whose entry at position `x` (from `0`) is
`(σ(x + 1), g(x + 1))`, or `(0, 1)` when `x + 1` is not in the domain of `σ`. The monoid is the
`ListMonoid` of these words, and the algebra `F[G ≀ R_n]` is Mathlib's `MonoidAlgebra` of it. As in
the record, the words are ordered lexicographically, with the letters ordered as `(0, 1)` first and
then `(v, eG k)` by `v` and then by `k`. The number of elements, `∑_k C(n, k)^2 k! |G|^k`, is not
proved; the tests check it for `G = ℤ/2` with `n ≤ 2` and for `G = S₃` with `n ≤ 1`. -/

namespace Catalogue

open OpenTanuki Module

namespace WreathRookMonoidAlgebras

/-- The letters of the words: `(0, 1)` for a point outside the domain, then the pairs `(v, eG k)`
for `1 ≤ v ≤ n` and `k < m`, by `v` and then by `k`. -/
def letters {G : Type*} [Group G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) : List (ℕ × G) :=
  (0, 1) :: (pid n).flatMap fun v => (List.finRange m).map fun k => (v, eG k)

/-- The image of a letter `(τ(x), h(x))` under left multiplication by `(σ, g)`: `(0, 1)` when
`τ(x)` is undefined or not in the domain of `σ`, and `(σ(τ(x)), g(τ(x)) h(x))` otherwise. -/
def act {G : Type*} [Group G] (f : List (ℕ × G)) (p : ℕ × G) : ℕ × G :=
  if p.1 = 0 then (0, 1) else
    let r := f.getD (p.1 - 1) (0, 1)
    if r.1 = 0 then (0, 1) else (r.1, r.2 * p.2)

/-- The product `(σ, g)(τ, h) := (στ, x ↦ g(τ(x)) h(x))` of words. -/
def mul {G : Type*} [Group G] (f g : List (ℕ × G)) : List (ℕ × G) :=
  g.map (act f)

/-- The condition that the partial map of a word is injective: its nonzero first components are
distinct. -/
def IsInjective {G : Type*} (f : List (ℕ × G)) : Bool :=
  decide ((f.map Prod.fst).filter (· ≠ 0)).Nodup

/-- The undefined letter is fixed by every left multiplication. -/
theorem act_zero {G : Type*} [Group G] (f : List (ℕ × G)) : act f (0, 1) = (0, 1) := by
  simp [act]

/-- Entries of a product, with the undefined letter as default. -/
theorem getD_map_act {G : Type*} [Group G] (f g : List (ℕ × G)) (i : ℕ) :
    (g.map (act f)).getD i (0, 1) = act f (g.getD i (0, 1)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases g[i]? <;> simp [act_zero]

/-- The image of a defined letter. -/
theorem act_of_ne {G : Type*} [Group G] (f : List (ℕ × G)) {p : ℕ × G} (hp : p.1 ≠ 0) :
    act f p = if (f.getD (p.1 - 1) (0, 1)).1 = 0 then (0, 1)
      else ((f.getD (p.1 - 1) (0, 1)).1, (f.getD (p.1 - 1) (0, 1)).2 * p.2) := by
  simp [act, hp]

/-- The product of words is associative. -/
theorem mul_assoc {G : Type*} [Group G] (f g h : List (ℕ × G)) :
    mul (mul f g) h = mul f (mul g h) := by
  simp only [mul, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  rw [Function.comp_apply]
  by_cases hp : p.1 = 0
  · simp [act, hp]
  · rw [act_of_ne _ hp, getD_map_act, act_of_ne g hp]
    generalize g.getD (p.1 - 1) (0, 1) = p'
    by_cases hp' : p'.1 = 0
    · simp [act, hp']
    · rw [act_of_ne f hp']
      simp only [hp', ↓reduceIte]
      rw [act_of_ne f (show (p'.1, p'.2 * p.2).1 ≠ 0 from hp')]
      by_cases hr : (f.getD (p'.1 - 1) (0, 1)).1 = 0
      · simp only [hr, ↓reduceIte]
      · simp only [hr, ↓reduceIte, _root_.mul_assoc]

/-- The partial map of a product is the composite of the partial maps. -/
theorem map_fst_mul {G : Type*} [Group G] (f g : List (ℕ × G)) :
    (mul f g).map Prod.fst = pmul (f.map Prod.fst) (g.map Prod.fst) := by
  simp only [mul, pmul, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, act]
  by_cases hp : p.1 = 0
  · simp [hp]
  · have : (f.map Prod.fst).getD (p.1 - 1) 0 = (f.getD (p.1 - 1) (0, 1)).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases f[p.1 - 1]? <;> rfl
    rw [this]
    by_cases hr : (f.getD (p.1 - 1) (0, 1)).1 = 0
    · simp only [hp, hr, ↓reduceIte]
    · simp only [hp, hr, ↓reduceIte]

/-- The letters are the undefined letter and the pairs `(v, g)` with `1 ≤ v ≤ n`. -/
theorem mem_letters {G : Type*} [Group G] {n m : ℕ} {eG : Fin m ≃ G} {p : ℕ × G} :
    p ∈ letters n eG ↔ p = (0, 1) ∨ p.1 ∈ pid n := by
  simp only [letters, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (h | ⟨v, hv, k, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hv
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨p.1, h, eG.symm p.2, by simp⟩

/-- The letters are listed once each. -/
theorem nodup_letters {G : Type*} [Group G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) :
    (letters n eG).Nodup := by
  refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨v, hv, k, -, hk⟩ := h
    exact pid_ne_zero hv (congrArg Prod.fst hk)
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ => (List.nodup_finRange m).map fun k k' h => eG.injective
      (congrArg Prod.snd h), ?_⟩
    refine (pid_pairwise_lt n).imp fun {v v'} hvv' => ?_
    simp only [Function.onFun, List.disjoint_iff_ne, List.mem_map]
    rintro _ ⟨k, -, rfl⟩ _ ⟨k', -, rfl⟩ h
    exact absurd (congrArg Prod.fst h) (Nat.ne_of_lt hvv')

/-- A letter whose first component is `0` is the undefined letter. -/
theorem eq_of_mem_letters {G : Type*} [Group G] {n m : ℕ} {eG : Fin m ≃ G} {p : ℕ × G}
    (hp : p ∈ letters n eG) (h0 : p.1 = 0) : p = (0, 1) := by
  rcases mem_letters.mp hp with h | h
  · exact h
  · exact absurd h0 (pid_ne_zero h)

end WreathRookMonoidAlgebras

/-- The wreath product monoid `G ≀ R_n` of a finite group `G`, enumerated by `eG`, and the rook
monoid: the pairs `(σ, g)` of a partial bijection `σ` of `{1, …, n}` and a function `g` from the
domain of `σ` to `G`, with the product `(σ, g)(τ, h) := (στ, x ↦ g(τ(x)) h(x))`, as the words of
length `n` over `letters n eG` whose partial maps are injective, in lexicographic order. -/
def WreathRookMonoidAlgebras.monoid {G : Type*} [Group G] [DecidableEq G] (n : ℕ) {m : ℕ}
    (eG : Fin m ≃ G) : ListMonoid (List (ℕ × G)) where
  elems := (words (WreathRookMonoidAlgebras.letters n eG) n).filter
    WreathRookMonoidAlgebras.IsInjective
  mul := WreathRookMonoidAlgebras.mul
  one := (pid n).map fun v => (v, 1)
  nodup := (nodup_words (WreathRookMonoidAlgebras.nodup_letters n eG) n).filter _
  one_mem := by
    refine List.mem_filter.mpr ⟨mem_words.mpr ⟨by simp [pid], fun p hp => ?_⟩, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      exact WreathRookMonoidAlgebras.mem_letters.mpr (Or.inr hv)
    · simp only [WreathRookMonoidAlgebras.IsInjective, List.map_map, decide_eq_true_eq]
      simp only [Function.comp_def, List.map_id']
      rw [filter_pid]
      exact (pid_pairwise_lt n).imp Nat.ne_of_lt
  mul_mem := by
    intro f hf g hg
    simp only [List.mem_filter, mem_words] at hf hg ⊢
    refine ⟨⟨by simp [WreathRookMonoidAlgebras.mul, hg.1.1], fun p hp => ?_⟩, ?_⟩
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
      simp only [WreathRookMonoidAlgebras.act]
      split_ifs with h₁ h₂
      · exact WreathRookMonoidAlgebras.mem_letters.mpr (Or.inl rfl)
      · exact WreathRookMonoidAlgebras.mem_letters.mpr (Or.inl rfl)
      · refine WreathRookMonoidAlgebras.mem_letters.mpr (Or.inr ?_)
        rw [List.getD_eq_getElem?_getD] at h₂ ⊢
        cases hr : f[q.1 - 1]? with
        | none => simp [hr] at h₂
        | some r =>
          have := hf.1.2 r (List.mem_of_getElem? hr)
          simp only [Option.getD_some]
          rcases WreathRookMonoidAlgebras.mem_letters.mp this with h | h
          · simp [hr, h] at h₂
          · exact h
    · simp only [WreathRookMonoidAlgebras.IsInjective, decide_eq_true_eq] at hf hg ⊢
      rw [WreathRookMonoidAlgebras.map_fst_mul]
      refine pairwise_pmul hg.2 fun u v _ _ huv hfu hfv => ?_
      rcases Nat.lt_or_gt_of_ne huv with h | h
      · exact getD_rel_of_pairwise hf.2 (by omega) hfu hfv
      · exact (getD_rel_of_pairwise hf.2 (by omega) hfv hfu).symm
  one_mul := by
    intro f hf
    simp only [List.mem_filter, mem_words] at hf
    conv_rhs => rw [← List.map_id f]
    refine List.map_congr_left fun p hp => ?_
    have hpl := hf.1.2 p hp
    simp only [WreathRookMonoidAlgebras.act, id]
    by_cases h0 : p.1 = 0
    · simp [WreathRookMonoidAlgebras.eq_of_mem_letters hpl h0]
    · rcases WreathRookMonoidAlgebras.mem_letters.mp hpl with h | h
      · exact absurd (by rw [h]) h0
      · have hn : p.1 - 1 < n := by
          simp only [pid, List.mem_map, List.mem_range] at h
          omega
        have hget : ((pid n).map fun v => (v, (1 : G))).getD (p.1 - 1) (0, 1) = (p.1, 1) := by
          have hlen : p.1 - 1 < ((pid n).map fun v => (v, (1 : G))).length := by simp [pid, hn]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
          simp only [List.getElem_map, pid, List.getElem_range, Prod.mk.injEq, and_true]
          omega
        rw [hget]
        simp [h0]
  mul_one := by
    intro f hf
    simp only [List.mem_filter, mem_words] at hf
    apply List.ext_getElem
    · simp [WreathRookMonoidAlgebras.mul, pid, hf.1.1]
    · intro i h₁ h₂
      simp only [WreathRookMonoidAlgebras.mul, pid, List.map_map, List.getElem_map,
        List.getElem_range, Function.comp_apply, WreathRookMonoidAlgebras.act,
        Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h₂, Option.getD_some, _root_.mul_one]
      split_ifs with h
      · exact (WreathRookMonoidAlgebras.eq_of_mem_letters (hf.1.2 _ (List.getElem_mem _)) h).symm
      · rfl
  mul_assoc := fun f _ g _ h _ => WreathRookMonoidAlgebras.mul_assoc f g h

/-- The wreath rook monoid algebra `F[G ≀ R_n]` over a field `F`: the algebra with basis `e_m` for
`m ∈ G ≀ R_n` and product `e_m e_{m'} := e_{m m'}`. The record takes `n ≥ 1`; the definition also
accepts `n = 0`. -/
abbrev WreathRookMonoidAlgebras {G : Type*} [Group G] [DecidableEq G] (n : ℕ) {m : ℕ}
    (eG : Fin m ≃ G) (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (WreathRookMonoidAlgebras.monoid n eG).Carrier

/-- The basis `e_m` of `F[G ≀ R_n]`, in the lexicographic order of the words. -/
noncomputable def WreathRookMonoidAlgebras.basis {G : Type*} [Group G] [DecidableEq G] (n : ℕ)
    {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    Basis (Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length) F
      (WreathRookMonoidAlgebras n eG F) :=
  (WreathRookMonoidAlgebras.monoid n eG).basis F

/-- Multiplication of the wreath rook monoid algebra, the bilinear map `(x, y) ↦ xy` of
`F[G ≀ R_n]`, whose coordinates are `z_p := ∑_{m m' = p} x_m y_{m'}`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def wreathRookMonoidMultiplication {G : Type*} [Group G] [DecidableEq G] (n : ℕ)
    {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    WreathRookMonoidAlgebras n eG F →ₗ[F] WreathRookMonoidAlgebras n eG F →ₗ[F]
      WreathRookMonoidAlgebras n eG F :=
  LinearMap.mul F (WreathRookMonoidAlgebras n eG F)

/-- Squaring in `F[G ≀ R_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_m` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def wreathRookMonoidSquaring {G : Type*} [Group G] [DecidableEq G] (n : ℕ) {m : ℕ}
    (eG : Fin m ≃ G) (F : Type*) [Field F] :
    Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length →
      MvPolynomial (Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length) F :=
  diagonalPolynomial (WreathRookMonoidAlgebras.basis n eG F) (WreathRookMonoidAlgebras.basis n eG F)
    (LinearMap.mul F (WreathRookMonoidAlgebras n eG F))

/-- The commutator of `F[G ≀ R_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`;
the definition also accepts `n = 0`. -/
noncomputable def wreathRookMonoidCommutator {G : Type*} [Group G] [DecidableEq G] (n : ℕ)
    {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    WreathRookMonoidAlgebras n eG F →ₗ[F] WreathRookMonoidAlgebras n eG F →ₗ[F]
      WreathRookMonoidAlgebras n eG F :=
  LinearMap.mul F (WreathRookMonoidAlgebras n eG F) -
    (LinearMap.mul F (WreathRookMonoidAlgebras n eG F)).flip

/-- The inverse `m⁻¹ := (σ⁻¹, y ↦ g(σ⁻¹(y))⁻¹)` of `m = (σ, g)` written as a word: the entry at
position `y` is `(x, g(x)⁻¹)` when `σ(x) = y + 1`, and `(0, 1)` when `y + 1` is not in the image. -/
def WreathRookMonoidAlgebras.inv {G : Type*} [Group G] (n : ℕ) (f : List (ℕ × G)) :
    List (ℕ × G) :=
  (List.range n).map fun y =>
    match f.findIdx? fun p => p.1 == y + 1 with
    | some x => (x + 1, (f.getD x (0, 1)).2⁻¹)
    | none => (0, 1)

/-- The anti-involution `x* := ∑_m x_m e_{m⁻¹}` of `F[G ≀ R_n]`: the linear map that sends `e_m` to
the sum of the basis elements `e_{m'}` with `m' = m⁻¹`, which is `e_{m⁻¹}`. The record takes
`n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def wreathRookMonoidAntiInvolution {G : Type*} [Group G] [DecidableEq G] (n : ℕ)
    {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    WreathRookMonoidAlgebras n eG F →ₗ[F] WreathRookMonoidAlgebras n eG F :=
  basisRelabel (WreathRookMonoidAlgebras.basis n eG F) fun a c =>
    decide (WreathRookMonoidAlgebras.inv n ((WreathRookMonoidAlgebras.monoid n eG).elems.get a) =
      (WreathRookMonoidAlgebras.monoid n eG).elems.get c)

end Catalogue
