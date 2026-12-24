import Catalogue.WreathRookMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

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

The record's claim that `ℂ[G ≀ R_n]` is semisimple, by Munn's theorem on the algebras of finite
inverse semigroups, is not proved here. -/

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

end WreathRookMonoidAlgebras

end Catalogue
