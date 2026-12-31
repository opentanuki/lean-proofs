import Catalogue.ChevalleyGroupsG2
import Catalogue.ChevalleyGroupAlgebrasG2
import Catalogue.Properties.Support.ChevalleyCommutators
import Catalogue.Properties.ChevalleyGroupsG2Checks
import Mathlib.Data.Fintype.Card

/-! The group properties that the record O000510 asserts of the Chevalley groups `G_2(K)`, and the
noncommutativity of their group algebras (record O000554).

The roots are numbered as in the datum: `a := 0` (short) and `b := 1` (long) are the simple roots,
followed by `a + b`, `2a + b`, `3a + b`, `3a + 2b` and the negatives `6` to `11`; the long roots
are `1, 4, 5, 7, 10, 11`.

* Every long root element is a commutator of two long root elements,
  `x_g(t) = [x_c(s t), x_d(e)]` with `s, e = ±1`. These elements form a set closed under taking
  commutators and containing elements other than `1`, so `G_2(K)` is not solvable
  (`not_isSolvableGroup`), hence not nilpotent, for every field `K`; two of them do not commute,
  so `G_2(K)` is not abelian and not cyclic, and its group algebra over a nonzero commutative ring
  is not commutative.
* For a short root `a` and a long root `b` at the angle `5π/6`, the commutator is
  `[x_a(t), x_b(u)] = x_{a+b}(c_1 t u) x_{2a+b}(c_2 t^2 u) x_{3a+b}(c_3 t^3 u) x_{3a+2b}(c_4 t^3 u^2)` with
  `c_1, c_2 = ±1`. Modulo the commutator subgroup `H`, which contains the long root elements,
  `x_{a+b}(c_1 t u) x_{2a+b}(c_2 t^2 u) ∈ H` for all `t, u`; comparing `t = λ, u = w` with
  `t = 1, u = λ^2 w` gives `x_{a+b}(c_1 (λ - λ^2) w) ∈ H`, and every value is of this form when some
  `λ ∈ K` differs from `0` and `1`. Four such pairs cover the six short roots, so `G_2(K)` is
  perfect when `K` has at least three elements (`isPerfectGroup`). -/

namespace Catalogue.Properties.ChevalleyGroupsG2

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyRootElementsPoly Catalogue.Properties.ChevalleyCommutators
  Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsG2Checks
open scoped commutatorElement

section Generic

variable {D : ChevalleyData} {K : Type*} [Field K]

theorem rootElt_eq_comm {a b g : ℕ} (ha : HasInverses D K a) (hb : HasInverses D K b)
    (hg : HasInverses D K g) (ha' : a < 2 * D.npos) (hb' : b < 2 * D.npos) (hg' : g < 2 * D.npos)
    {x y z : K} (e : D.rootElement K a x * D.rootElement K b y * D.rootElement K a (-x) *
      D.rootElement K b (-y) = D.rootElement K g z) :
    rootElt D K g hg hg' z = ⁅rootElt D K a ha ha' x, rootElt D K b hb hb' y⁆ :=
  Subtype.ext (Units.ext (by rw [commutator_val, e]; rfl))

theorem comm_eq_prod4 {a b g1 g2 g3 g4 : ℕ} (ha : HasInverses D K a) (hb : HasInverses D K b)
    (h1 : HasInverses D K g1) (h2 : HasInverses D K g2) (h3 : HasInverses D K g3)
    (h4 : HasInverses D K g4) (ha' : a < 2 * D.npos) (hb' : b < 2 * D.npos)
    (h1' : g1 < 2 * D.npos) (h2' : g2 < 2 * D.npos) (h3' : g3 < 2 * D.npos)
    (h4' : g4 < 2 * D.npos) {x y p1 p2 p3 p4 : K}
    (e : D.rootElement K a x * D.rootElement K b y * D.rootElement K a (-x) *
      D.rootElement K b (-y) = D.rootElement K g1 p1 * D.rootElement K g2 p2 *
        D.rootElement K g3 p3 * D.rootElement K g4 p4) :
    ⁅rootElt D K a ha ha' x, rootElt D K b hb hb' y⁆ = rootElt D K g1 h1 h1' p1 *
      rootElt D K g2 h2 h2' p2 * rootElt D K g3 h3 h3' p3 * rootElt D K g4 h4 h4' p4 :=
  Subtype.ext (Units.ext (by rw [commutator_val, e]; rfl))

end Generic

/-- The tables describe the root elements of type $G_2$. -/
theorem tablesFor : TablesFor G2.data tabs where
  sorted := sorted
  dim_le := by decide
  len_le := by decide +kernel
  ok := by
    have hlen : tabs.length = 12 := by decide +kernel
    rw [hlen]
    exact ok

/-- Let `K` be a field. Then every root element of `G_2(K)` has the inverse `x_i(t)^{-1} = x_i(-t)`. -/
theorem hasInverses (K : Type*) [Field K] : ∀ i < 2 * G2.data.npos, HasInverses G2.data K i := by
  intro i hi t
  have := rootProdM_eq tablesFor (inv i hi) K (by simp) t t
  simpa [rootProdM, monoEval] using this

section Group

variable (K : Type*) [Field K]

/-- The root element `x_g(t)` as an element of `G_2(K)`. -/
abbrev elt (g : ℕ) (hg : g < 12) (t : K) : ↥(G2.data.group K) :=
  rootElt G2.data K g (hasInverses K g hg) hg t

/-- The commutator subgroup of `G_2(K)`. -/
abbrev H : Subgroup ↥(G2.data.group K) := commutator ↥(G2.data.group K)

theorem long_of {g a b : ℕ} {s e : ℤ} (h : checkEqT G2.data.dim tabs 0
    [(a, s, 1, 0), (b, e, 0, 0), (a, -s, 1, 0), (b, -e, 0, 0)] [(g, 1, 1, 0)] = true) (t : K) :
    G2.data.rootElement K a (s * t) * G2.data.rootElement K b e *
      G2.data.rootElement K a (-(s * t)) * G2.data.rootElement K b (-e) =
      G2.data.rootElement K g t := by
  have := rootProdM_eq tablesFor h K (by simp) t t
  simpa [rootProdM, monoEval, mul_assoc] using this

theorem elt_eq_commutator {g a b : ℕ} (hg : g < 12) (ha : a < 12) (hb : b < 12) {s e : ℤ}
    (h : checkEqT G2.data.dim tabs 0
      [(a, s, 1, 0), (b, e, 0, 0), (a, -s, 1, 0), (b, -e, 0, 0)] [(g, 1, 1, 0)] = true) (t : K) :
    elt K g hg t = ⁅elt K a ha (s * t), elt K b hb e⁆ :=
  rootElt_eq_comm _ _ _ _ _ _ (long_of K h t)

/-- The long roots of type $G_2$. -/
def longRoots : List ℕ := [1, 4, 5, 7, 10, 11]

/-- Let `g` be a long root. Then `x_g(t)` is a commutator `[x_c(s t), x_d(e)]` of two long root
elements, with `s, e = ±1`. -/
theorem long_comm {g : ℕ} (hg : g ∈ longRoots) : ∃ (hg' : g < 12) (c : ℕ) (hc : c < 12)
    (_ : c ∈ longRoots) (d : ℕ) (hd : d < 12) (_ : d ∈ longRoots) (s e : ℤ),
    ∀ t : K, elt K g hg' t = ⁅elt K c hc (s * t), elt K d hd e⁆ := by
  simp only [longRoots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, 5, by decide, by decide, 10, by decide, by decide, -1, 1,
      elt_eq_commutator K _ _ _ long_1⟩
  · exact ⟨by decide, 5, by decide, by decide, 7, by decide, by decide, 1, 1,
      elt_eq_commutator K _ _ _ long_4⟩
  · exact ⟨by decide, 1, by decide, by decide, 4, by decide, by decide, -1, 1,
      elt_eq_commutator K _ _ _ long_5⟩
  · exact ⟨by decide, 4, by decide, by decide, 11, by decide, by decide, -1, 1,
      elt_eq_commutator K _ _ _ long_7⟩
  · exact ⟨by decide, 1, by decide, by decide, 11, by decide, by decide, 1, 1,
      elt_eq_commutator K _ _ _ long_10⟩
  · exact ⟨by decide, 7, by decide, by decide, 10, by decide, by decide, 1, 1,
      elt_eq_commutator K _ _ _ long_11⟩

/-- Let `g` be a long root. Then `x_g(t)` lies in the commutator subgroup of `G_2(K)`. -/
theorem long_mem {g : ℕ} (hg : g ∈ longRoots) (hg' : g < 12) (t : K) : elt K g hg' t ∈ H K := by
  obtain ⟨hg'', c, hc, -, d, hd, -, s, e, h⟩ := long_comm K hg
  rw [h t]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The long root element `x_1(-1)` is not `1`. -/
theorem elt_one_ne : elt K 1 (by decide) ((-1 : ℤ) : K) ≠ 1 := by
  intro e
  have h := congrArg (fun x : ↥(G2.data.group K) =>
    ((x : GL (Fin G2.data.dim) K) : Matrix (Fin G2.data.dim) (Fin G2.data.dim) K)) e
  exact rootElement_ne_one tablesFor (by decide +kernel) (-1) ⟨2, by decide⟩ ⟨0, by decide⟩
    (by decide) (by decide +kernel) h

/-- The root elements `x_5(1)` and `x_{10}(1)` of `G_2(K)` do not commute. -/
theorem mul_ne : elt K 5 (by decide) (((-1 : ℤ) : K) * ((-1 : ℤ) : K)) * elt K 10 (by decide) ((1 : ℤ) : K) ≠
    elt K 10 (by decide) ((1 : ℤ) : K) * elt K 5 (by decide) (((-1 : ℤ) : K) * ((-1 : ℤ) : K)) := by
  have e := long_of K long_1 ((-1 : ℤ) : K)
  have hne : G2.data.rootElement K 1 ((-1 : ℤ) : K) ≠ 1 :=
    rootElement_ne_one tablesFor (by decide +kernel) (-1) ⟨2, by decide⟩ ⟨0, by decide⟩
      (by decide) (by decide +kernel)
  exact mul_ne_of_commutator _ _ _ _ e hne

end Group

/-- Let `K` be a field. Then the Chevalley group `G_2(K)` is not abelian. -/
theorem not_isCommutative (K : Type*) [Field K] : ¬ IsCommutative (ChevalleyGroupsG2 K) :=
  SimpleGroups.not_isCommutative_of_mul_ne (mul_ne K)

/-- Let `K` be a field. Then the Chevalley group `G_2(K)` is not cyclic, since it is not abelian. -/
theorem not_isCyclicGroup (K : Type*) [Field K] : ¬ IsCyclicGroup (ChevalleyGroupsG2 K) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative K)

/-- Let `K` be a field. Then the Chevalley group `G_2(K)` is not solvable: its long root elements
form a set closed under commutators that contains elements other than `1`. -/
theorem not_isSolvableGroup (K : Type*) [Field K] : ¬ IsSolvableGroup (ChevalleyGroupsG2 K) := by
  refine UnprovedSimpleGroups.Siegel.not_isSolvable_of_commutator_closed
    {x | ∃ (g : ℕ) (hg : g < 12), g ∈ longRoots ∧ ∃ t : K, x = elt K g hg t}
    ⟨_, ⟨1, by decide, by decide, _, rfl⟩, elt_one_ne K⟩ ?_
  rintro x ⟨g, hg, hgl, t, rfl⟩
  obtain ⟨hg', c, hc, hcl, d, hd, hdl, s, e, h⟩ := long_comm K hgl
  exact ⟨_, ⟨c, hc, hcl, _, rfl⟩, _, ⟨d, hd, hdl, _, rfl⟩, h t⟩

/-- Let `K` be a field. Then the Chevalley group `G_2(K)` is not nilpotent, since it is not
solvable. -/
theorem not_isNilpotentGroup (K : Type*) [Field K] : ¬ IsNilpotentGroup (ChevalleyGroupsG2 K) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup K)

/-- Let `K` be a field and let `R` be a nonzero commutative ring. Then the group algebra
`R[G_2(K)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (K : Type*) [Field K] (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsCommutative (ChevalleyGroupAlgebrasG2 K R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative K) R

section Perfect

variable (K : Type*) [Field K]

theorem elt_inv {g : ℕ} (hg : g < 12) (p : K) : (elt K g hg p)⁻¹ = elt K g hg (-p) :=
  Subtype.ext (rootUnit_inv _ p)

theorem elt_congr {g : ℕ} (hg : g < 12) {p q : K} (h : p = q) : elt K g hg p = elt K g hg q := by
  rw [h]

/-- The commutator `[x_a(t), x_b(u)]` of a short and a long root element, as a product of four root
elements. -/
theorem rel_elt {a b g1 g2 g3 g4 : ℕ} (ha : a < 12) (hb : b < 12) (h1 : g1 < 12) (h2 : g2 < 12)
    (h3 : g3 < 12) (h4 : g4 < 12) {c1 c2 c3 c4 : ℤ}
    (rel : checkEqT G2.data.dim tabs 0 [(a, 1, 1, 0), (b, 1, 0, 1), (a, -1, 1, 0), (b, -1, 0, 1)]
      [(g1, c1, 1, 1), (g2, c2, 2, 1), (g3, c3, 3, 1), (g4, c4, 3, 2)] = true) (t u : K) :
    ⁅elt K a ha t, elt K b hb u⁆ = elt K g1 h1 (c1 * t * u) * elt K g2 h2 (c2 * t ^ 2 * u) *
      elt K g3 h3 (c3 * t ^ 3 * u) * elt K g4 h4 (c4 * t ^ 3 * u ^ 2) := by
  refine comm_eq_prod4 _ _ _ _ _ _ _ _ _ _ _ _ ?_
  have := rootProdM_eq tablesFor rel K (by simp) t u
  simpa [rootProdM, monoEval, mul_assoc] using this

/-- The short root element `x_g` is additive: `x_g(p) x_g(q) = x_g(p + q)`. -/
theorem add_elt {g : ℕ} (hg : g < 12)
    (h : checkEqP G2.data.dim tabs 0 [(g, [[], [1]]), (g, [[0, 1]])] [(g, [[0, 1], [1]])] = true)
    (p q : K) : elt K g hg p * elt K g hg q = elt K g hg (p + q) := by
  have := rootProdP_eq tablesFor h K (by simp) p q
  have e1 : P2.eval p q [[], [1]] = p := by simp only [P2.eval, Poly.eval]; push_cast; ring
  have e2 : P2.eval p q [[0, 1]] = q := by simp only [P2.eval, Poly.eval]; push_cast; ring
  have e3 : P2.eval p q [[0, 1], [1]] = p + q := by
    simp only [P2.eval, Poly.eval]; push_cast; ring
  simp only [rootProdP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e1,
    e2, e3] at this
  exact Subtype.ext (Units.ext this)

/-- Let `a` be a short and `b` a long root with the commutator relation `rel`, and let `λ ∈ K`
differ from `0` and `1`. Then the root elements of `a + b` and `2a + b` lie in the commutator
subgroup. -/
theorem short_mem {a b g1 g2 g3 g4 : ℕ} (ha : a < 12) (hb : b < 12) (h1 : g1 < 12) (h2 : g2 < 12)
    (h3 : g3 < 12) (h4 : g4 < 12) {c1 c2 c3 c4 : ℤ} (hc1 : c1 = 1 ∨ c1 = -1)
    (hc2 : c2 = 1 ∨ c2 = -1)
    (rel : checkEqT G2.data.dim tabs 0 [(a, 1, 1, 0), (b, 1, 0, 1), (a, -1, 1, 0), (b, -1, 0, 1)]
      [(g1, c1, 1, 1), (g2, c2, 2, 1), (g3, c3, 3, 1), (g4, c4, 3, 2)] = true)
    (add1 : checkEqP G2.data.dim tabs 0 [(g1, [[], [1]]), (g1, [[0, 1]])] [(g1, [[0, 1], [1]])] =
      true)
    (m3 : ∀ v, elt K g3 h3 v ∈ H K) (m4 : ∀ v, elt K g4 h4 v ∈ H K) {l : K} (hl0 : l ≠ 0)
    (hl1 : l ≠ 1) (v : K) : elt K g1 h1 v ∈ H K ∧ elt K g2 h2 v ∈ H K := by
  have hc1' : (c1 : K) ≠ 0 := by rcases hc1 with rfl | rfl <;> simp
  have hc2' : (c2 : K) ≠ 0 := by rcases hc2 with rfl | rfl <;> simp
  -- the product of the first two factors lies in `H`
  have P : ∀ t u : K, elt K g1 h1 (c1 * t * u) * elt K g2 h2 (c2 * t ^ 2 * u) ∈ H K := by
    intro t u
    have hc : ⁅elt K a ha t, elt K b hb u⁆ ∈ H K :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [rel_elt K ha hb h1 h2 h3 h4 rel t u] at hc
    have := (H K).mul_mem ((H K).mul_mem hc ((H K).inv_mem (m4 (c4 * t ^ 3 * u ^ 2))))
      ((H K).inv_mem (m3 (c3 * t ^ 3 * u)))
    simpa [mul_assoc] using this
  have hl : (c1 : K) * (l - l ^ 2) ≠ 0 :=
    mul_ne_zero hc1' (by
      rw [show l - l ^ 2 = l * (1 - l) by ring]
      exact mul_ne_zero hl0 (sub_ne_zero.mpr (Ne.symm hl1)))
  -- the root elements of `g1`
  have m1 : ∀ v : K, elt K g1 h1 v ∈ H K := by
    intro v
    set w := v / ((c1 : K) * (l - l ^ 2))
    have hA := P l w
    have hB := (H K).inv_mem (P 1 (l ^ 2 * w))
    have hAB := (H K).mul_mem hA hB
    rw [mul_inv_rev, elt_inv, elt_inv] at hAB
    have e2 : elt K g2 h2 ((c2 : K) * l ^ 2 * w) * elt K g2 h2 (-((c2 : K) * 1 ^ 2 * (l ^ 2 * w))) = 1 := by
      rw [elt_congr K h2 (show -((c2 : K) * 1 ^ 2 * (l ^ 2 * w)) = -((c2 : K) * l ^ 2 * w) by ring),
        ← elt_inv, mul_inv_cancel]
    have hv : (c1 : K) * l * w + -((c1 : K) * 1 * (l ^ 2 * w)) = v := by
      simp only [w]; field_simp; ring
    have key : elt K g1 h1 (c1 * l * w) * elt K g2 h2 (c2 * l ^ 2 * w) *
        (elt K g2 h2 (-(c2 * 1 ^ 2 * (l ^ 2 * w))) * elt K g1 h1 (-(c1 * 1 * (l ^ 2 * w)))) =
        elt K g1 h1 v := by
      rw [mul_assoc, ← mul_assoc (elt K g2 h2 _), e2, one_mul, add_elt K h1 add1, hv]
    rw [key] at hAB
    exact hAB
  refine ⟨m1 v, ?_⟩
  have hB := P 1 (v / c2)
  have h1' := (H K).mul_mem ((H K).inv_mem (m1 (c1 * 1 * (v / c2)))) hB
  rw [inv_mul_cancel_left] at h1'
  convert h1' using 2
  field_simp

theorem exists_ne_zero_one [Fintype K] (hK : 3 ≤ Fintype.card K) : ∃ l : K, l ≠ 0 ∧ l ≠ 1 := by
  classical
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · simp [h x hx]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  have h2 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
  omega

end Perfect

/-- Let `K` be a finite field with at least three elements. Then the Chevalley group `G_2(K)` is
perfect. -/
theorem isPerfectGroup (K : Type*) [Field K] [Fintype K] (hK : 3 ≤ Fintype.card K) :
    IsPerfectGroup (ChevalleyGroupsG2 K) := by
  obtain ⟨l, hl0, hl1⟩ := exists_ne_zero_one K hK
  have L : ∀ g (hg : g < 12), g ∈ longRoots → ∀ v : K, elt K g hg v ∈ H K :=
    fun g hg hgl v => long_mem K hgl hg v
  have S01 := short_mem K (a := 0) (b := 1) (g1 := 2) (g2 := 3) (g3 := 4) (g4 := 5) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inl rfl) rel_0_1
    (add 2 (by decide)) (L 4 (by decide) (by decide)) (L 5 (by decide) (by decide)) hl0 hl1
  have S27 := short_mem K (a := 2) (b := 7) (g1 := 0) (g2 := 3) (g3 := 5) (g4 := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr rfl) rel_2_7
    (add 0 (by decide)) (L 5 (by decide) (by decide)) (L 4 (by decide) (by decide)) hl0 hl1
  have S67 := short_mem K (a := 6) (b := 7) (g1 := 8) (g2 := 9) (g3 := 10) (g4 := 11) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl) rel_6_7
    (add 8 (by decide)) (L 10 (by decide) (by decide)) (L 11 (by decide) (by decide)) hl0 hl1
  have S81 := short_mem K (a := 8) (b := 1) (g1 := 6) (g2 := 9) (g3 := 11) (g4 := 10) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr rfl) rel_8_1
    (add 6 (by decide)) (L 11 (by decide) (by decide)) (L 10 (by decide) (by decide)) hl0 hl1
  refine isPerfect_group (hasInverses K) fun g hg t => ?_
  have hg' : g < 12 := hg
  show elt K g hg' t ∈ H K
  interval_cases g
  · exact (S27 t).1
  · exact L 1 _ (by decide) t
  · exact (S01 t).1
  · exact (S01 t).2
  · exact L 4 _ (by decide) t
  · exact L 5 _ (by decide) t
  · exact (S81 t).1
  · exact L 7 _ (by decide) t
  · exact (S67 t).1
  · exact (S67 t).2
  · exact L 10 _ (by decide) t
  · exact L 11 _ (by decide) t

end Catalogue.Properties.ChevalleyGroupsG2
