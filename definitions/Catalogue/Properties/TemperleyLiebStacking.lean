import Catalogue.Properties.BrauerAlgebraStacking
import Catalogue.TemperleyLiebAlgebras

/-! The Temperley-Lieb algebras `TL_n(δ)` are associative and unital for every `n` (record O000257).

The Temperley-Lieb diagrams are the planar perfect matchings, listed through their Dyck words, and
their product is that of the Brauer algebras, whose stacking semantics
`Catalogue.Properties.BrauerAlgebraStacking` proves for all perfect matchings. What remains is that
the listed diagrams are exactly the planar matchings, each once, and that stacking keeps them
planar.

* A matching `g` of the boundary positions `0, …, N - 1` is noncrossing (`NC`) when the partner of
  every point strictly inside an arc lies strictly inside it. The stack algorithm `arcsAux` reads
  the arcs of a noncrossing matching off its word `W N g` (`U` at the first point of each arc):
  the stack before `i` holds the first points `o < i` of the arcs closing at `i` or later, largest
  on top (`opened_spec`), so `pf (arcs (W N g)) = g` (`pf_arcs_W`).
* The words of `dyckWordsAux` are exactly the words of the noncrossing perfect matchings
  (`exists_of_mem_dyckWordsAux`, `W_mem_dyckWordsAux`, through the first arc `(0, 2 m₁ + 1)` and
  the matchings inside and after it), without repetition (`nodup_dyckWordsAux`).
* Stacking keeps the diagrams planar (`planar_stack`): for the strand `P` from `a`, the parity of
  the number of points of `P` before a point, in the boundary order of either diagram, does not
  change along an arc outside `P` (`parity_arc`) and agrees on the two readings of a middle point
  (`cU_add_cL`), and on the outer points it counts the ends of `P` before the point (`cU_top`,
  `cL_bottom`); so every other strand has both ends on the same side of `P`.
* Hence the diagram of `n` vertical strands is listed, the stacked diagram of two listed diagrams is
  listed, and associativity and the identity follow from those of the Brauer algebras
  (`isAssociative`, `isUnital`). -/

namespace Catalogue.Properties.TemperleyLiebStacking

open Relation DiagramStacking BrauerAlgebraStacking TemperleyLiebAlgebras

/-! ### Noncrossing perfect matchings and their words -/

/-- `g` is a perfect matching of the points `0, …, N - 1`. -/
def PM (N : ℕ) (g : ℕ → ℕ) : Prop := ∀ y, y < N → g y < N ∧ g y ≠ y ∧ g (g y) = y

/-- The perfect matching `g` is noncrossing: every point strictly inside an arc `a < g a` has its
partner strictly inside the arc. -/
def NC (N : ℕ) (g : ℕ → ℕ) : Prop := ∀ a b, a < N → a < b → b < g a → a < g b ∧ g b < g a

/-- The word of a matching: `U` (`true`) at the first point of each arc and `D` at the second. -/
def W (N : ℕ) (g : ℕ → ℕ) : List Bool := (List.range N).map fun q => decide (q < g q)

/-- The open points before `i`, last opened first, as the stack of `arcsAux` holds them. -/
def opened (g : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => if i < g i then i :: opened g i else (opened g i).tail

/-- The arcs closed at the points `i, …, N - 1`, in order. -/
def closed (N : ℕ) (g : ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  ((List.range' i (N - i)).filter fun j => decide (g j < j)).map fun j => (g j, j)

variable {N : ℕ} {g : ℕ → ℕ}

/-- The stack before `i` holds the first points `o < i` of the arcs that close at `i` or later, in
decreasing order. -/
theorem opened_spec (hg : PM N g) (hnc : NC N g) :
    ∀ i, i ≤ N → (∀ o, o ∈ opened g i ↔ o < i ∧ i ≤ g o) ∧ (opened g i).Pairwise (· > ·) := by
  intro i
  induction i with
  | zero => intro _; simp [opened]
  | succ i ih =>
    intro hi
    obtain ⟨hmem, hpw⟩ := ih (by omega)
    have hgi := hg i (by omega)
    by_cases h : i < g i
    · simp only [opened, h, ite_true]
      refine ⟨fun o => ⟨fun ho => ?_, fun ho => ?_⟩, ?_⟩
      · rcases List.mem_cons.1 ho with rfl | ho
        · omega
        · obtain ⟨h1, h2⟩ := (hmem o).1 ho
          have : g o ≠ i := fun h' => by have := (hg o (by omega)).2.2; rw [h'] at this; omega
          omega
      · by_cases hoi : o = i
        · rw [hoi]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((hmem o).2 ⟨by omega, by omega⟩)
      · refine List.pairwise_cons.2 ⟨fun o ho => ((hmem o).1 ho).1, hpw⟩
    · simp only [opened, h, ite_false]
      have hgimem : g i ∈ opened g i := (hmem _).2 ⟨by omega, by rw [hgi.2.2]⟩
      -- the head of the stack is `g i`
      obtain ⟨hd, tl, htl⟩ : ∃ hd tl, opened g i = hd :: tl := by
        cases hop : opened g i with
        | nil => rw [hop] at hgimem; simp at hgimem
        | cons hd tl => exact ⟨hd, tl, rfl⟩
      rw [htl] at hmem hpw hgimem ⊢
      have hhd : hd = g i := by
        by_contra hne
        rcases List.mem_cons.1 hgimem with h' | h'
        · exact hne h'.symm
        have hgt : hd > g i := (List.pairwise_cons.1 hpw).1 _ h'
        obtain ⟨h1, h2⟩ := (hmem hd).1 List.mem_cons_self
        have hne' : g hd ≠ i := fun h' => hne (by rw [← h', (hg hd (by omega)).2.2])
        have := hnc (g i) hd (by omega) hgt (by rw [hgi.2.2]; omega)
        rw [hgi.2.2] at this
        omega
      subst hhd
      simp only [List.tail_cons]
      have hnot : g i ∉ tl := fun h' => by
        have := (List.pairwise_cons.1 hpw).1 _ h'; omega
      refine ⟨fun o => ⟨fun ho => ?_, fun ho => ?_⟩, (List.pairwise_cons.1 hpw).2⟩
      · obtain ⟨h1, h2⟩ := (hmem o).1 (List.mem_cons_of_mem _ ho)
        have hne : o ≠ g i := fun h' => hnot (h' ▸ ho)
        have : g o ≠ i := fun h' => hne (by rw [← h', (hg o (by omega)).2.2])
        omega
      · obtain ⟨ho1, ho2⟩ := ho
        have hoi : o ≠ i := fun h' => by rw [h'] at ho2; omega
        have hmo := (hmem o).2 ⟨by omega, by omega⟩
        rcases List.mem_cons.1 hmo with h' | h'
        · exfalso; rw [h', hgi.2.2] at ho2; omega
        · exact h'

theorem opened_head (hg : PM N g) (hnc : NC N g) {i : ℕ} (hi : i < N) (h : g i < i) :
    opened g i = g i :: opened g (i + 1) := by
  obtain ⟨hmem, hpw⟩ := opened_spec hg hnc i hi.le
  have hgi := hg i hi
  have hgimem : g i ∈ opened g i := (hmem _).2 ⟨by omega, by rw [hgi.2.2]⟩
  simp only [opened, show ¬ i < g i by omega, ite_false]
  obtain ⟨hd, tl, htl⟩ : ∃ hd tl, opened g i = hd :: tl := by
    cases hop : opened g i with
    | nil => rw [hop] at hgimem; simp at hgimem
    | cons hd tl => exact ⟨hd, tl, rfl⟩
  rw [htl] at hmem hpw hgimem ⊢
  simp only [List.tail_cons, List.cons.injEq, and_true]
  by_contra hne
  rcases List.mem_cons.1 hgimem with h' | h'
  · exact hne h'.symm
  have hgt : hd > g i := (List.pairwise_cons.1 hpw).1 _ h'
  obtain ⟨h1, h2⟩ := (hmem hd).1 List.mem_cons_self
  have hne' : g hd ≠ i := fun h' => hne (by rw [← h', (hg hd (by omega)).2.2])
  have := hnc (g i) hd (by omega) hgt (by rw [hgi.2.2]; omega)
  rw [hgi.2.2] at this
  omega

theorem W_drop {i : ℕ} (hi : i < N) :
    (W N g).drop i = decide (i < g i) :: (W N g).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [W]; omega)]
  simp [W]

theorem closed_succ {i : ℕ} (hi : i < N) :
    closed N g i = (if g i < i then [(g i, i)] else []) ++ closed N g (i + 1) := by
  unfold closed
  rw [show N - i = (N - (i + 1)) + 1 by omega, List.range'_succ, List.filter_cons]
  split_ifs with h1 h2 h2 <;> simp_all

/-- The stack algorithm `arcsAux` reads the arcs of a noncrossing perfect matching off its word. -/
theorem arcsAux_W (hg : PM N g) (hnc : NC N g) :
    ∀ k i, i + k = N → arcsAux ((W N g).drop i) i (opened g i) = closed N g i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : (W N g).drop i = [] := List.drop_eq_nil_of_le (by simp [W]; omega)
    rw [this]
    simp [arcsAux, closed, show N - i = 0 by omega]
  | succ k ih =>
    intro i hik
    have hi : i < N := by omega
    rw [W_drop hi, closed_succ hi]
    by_cases h : i < g i
    · rw [decide_eq_true h]
      simp only [arcsAux, show ¬ g i < i by omega, ite_false, List.nil_append]
      have := ih (i + 1) (by omega)
      rw [show opened g (i + 1) = i :: opened g i by simp [opened, h]] at this
      exact this
    · have h' : g i < i := by have := (hg i hi).2.1; omega
      rw [decide_eq_false h, opened_head hg hnc hi h']
      simp only [arcsAux, h', ite_true, List.singleton_append]
      rw [ih (i + 1) (by omega)]

/-- A list of pairs in which exactly one pair contains `y` is searched to that pair. -/
theorem find?_unique {L : List (ℕ × ℕ)} {y : ℕ} {e₀ : ℕ × ℕ} (he₀ : e₀ ∈ L)
    (hy : e₀.1 = y ∨ e₀.2 = y) (huniq : ∀ e ∈ L, (e.1 = y ∨ e.2 = y) → e = e₀) :
    L.find? (fun e => decide (e.1 = y ∨ e.2 = y)) = some e₀ := by
  induction L with
  | nil => simp at he₀
  | cons e L ih =>
    rw [List.find?_cons]
    by_cases he : e.1 = y ∨ e.2 = y
    · rw [decide_eq_true he]; simp only [Option.some.injEq]
      exact huniq e List.mem_cons_self he
    · rw [decide_eq_false he]
      rcases List.mem_cons.1 he₀ with h | h
      · exact absurd (h ▸ hy) he
      · exact ih h fun e' he' => huniq e' (List.mem_cons_of_mem _ he')

/-- The stack algorithm recovers a noncrossing perfect matching from its word: the partner of `y` in
the arcs of `W N g` is `g y`. -/
theorem pf_arcs_W (hg : PM N g) (hnc : NC N g) {y : ℕ} (hy : y < N) :
    pf (arcs (W N g)) y = g y := by
  have harcs : arcs (W N g) = closed N g 0 := by
    have := arcsAux_W hg hnc N 0 (by omega)
    simpa [arcs, opened] using this
  rw [harcs]
  have hgy := hg y hy
  have hmemc : ∀ j, (g j, j) ∈ closed N g 0 ↔ j < N ∧ g j < j := by
    intro j; unfold closed
    simp only [List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨j', ⟨⟨-, hj'⟩, hg'⟩, h1, h2⟩; subst h2; exact ⟨by omega, hg'⟩
    · rintro ⟨h1, h2⟩; exact ⟨j, ⟨⟨by omega, by omega⟩, h2⟩, rfl, rfl⟩
  have hform : ∀ e ∈ closed N g 0, ∃ j, j < N ∧ g j < j ∧ e = (g j, j) := by
    intro e he; unfold closed at he
    simp only [List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at he
    obtain ⟨j, ⟨⟨-, hj⟩, hgj⟩, rfl⟩ := he
    exact ⟨j, by omega, hgj, rfl⟩
  unfold pf
  by_cases hlt : g y < y
  · rw [find?_unique (y := y) (e₀ := (g y, y)) ((hmemc y).2 ⟨hy, hlt⟩) (Or.inr rfl) fun e he hey => ?_]
    · simp [hgy.2.1]
    · obtain ⟨j, hj, hgj, rfl⟩ := hform e he
      rcases hey with h | h
      · exfalso; simp only at h; have := (hg j hj).2.2; rw [h] at this; rw [this] at hlt; omega
      · simp only at h; subst h; rfl
  · have hlt' : y < g y := by omega
    rw [find?_unique (y := y) (e₀ := (y, g y)) (by
        have := (hmemc (g y)).2 ⟨hgy.1, by rw [hgy.2.2]; exact hlt'⟩
        rwa [hgy.2.2] at this) (Or.inl rfl) fun e he hey => ?_]
    · simp
    · obtain ⟨j, hj, hgj, rfl⟩ := hform e he
      rcases hey with h | h
      · simp only at h; have := (hg j hj).2.2; rw [h] at this; subst this; simp [h]
      · simp only at h; subst h; omega

/-! ### Dyck words and noncrossing matchings -/

/-- The matching `U w₁ D w₂` built from matchings `g₁` of `2 m₁` points and `g₂`: the first point
is matched with the point `2 m₁ + 1`, the points between follow `g₁`, and the points after follow
`g₂`. -/
def comb (m₁ : ℕ) (g₁ g₂ : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q = 0 then 2 * m₁ + 1
  else if q < 2 * m₁ + 1 then g₁ (q - 1) + 1
  else if q = 2 * m₁ + 1 then 0
  else g₂ (q - (2 * m₁ + 2)) + (2 * m₁ + 2)

theorem comb_PM {m₁ m₂ : ℕ} {g₁ g₂ : ℕ → ℕ} (h₁ : PM (2 * m₁) g₁) (h₂ : PM (2 * m₂) g₂) :
    PM (2 * (m₁ + m₂ + 1)) (comb m₁ g₁ g₂) := by
  intro y hy
  unfold comb
  by_cases y0 : y = 0
  · subst y0; simp; omega
  by_cases yL : y < 2 * m₁ + 1
  · have := h₁ (y - 1) (by omega)
    simp only [y0, yL, ite_false, ite_true, show ¬ g₁ (y - 1) + 1 = 0 by omega,
      show g₁ (y - 1) + 1 < 2 * m₁ + 1 by omega, Nat.add_sub_cancel, this.2.2]
    omega
  by_cases yL' : y = 2 * m₁ + 1
  · subst yL'; simp
  · have := h₂ (y - (2 * m₁ + 2)) (by omega)
    simp only [y0, yL, yL', ite_false, show ¬ g₂ (y - (2 * m₁ + 2)) + (2 * m₁ + 2) = 0 by omega,
      show ¬ g₂ (y - (2 * m₁ + 2)) + (2 * m₁ + 2) < 2 * m₁ + 1 by omega,
      show ¬ g₂ (y - (2 * m₁ + 2)) + (2 * m₁ + 2) = 2 * m₁ + 1 by omega, Nat.add_sub_cancel,
      this.2.2]
    omega

theorem comb_NC {m₁ m₂ : ℕ} {g₁ g₂ : ℕ → ℕ} (h₁ : PM (2 * m₁) g₁) (h₂ : PM (2 * m₂) g₂)
    (n₁ : NC (2 * m₁) g₁) (n₂ : NC (2 * m₂) g₂) : NC (2 * (m₁ + m₂ + 1)) (comb m₁ g₁ g₂) := by
  intro a b ha hab hb
  unfold comb at hb ⊢
  by_cases a0 : a = 0
  · subst a0
    simp only [ite_true] at hb
    have := h₁ (b - 1) (by omega)
    simp only [show ¬ b = 0 by omega, hb, ite_false, ite_true]
    omega
  by_cases aL : a < 2 * m₁ + 1
  · simp only [a0, aL, ite_false, ite_true] at hb ⊢
    have ha' := h₁ (a - 1) (by omega)
    have hbL : b < 2 * m₁ + 1 := by omega
    have := n₁ (a - 1) (b - 1) (by omega) (by omega) (by omega)
    simp only [show ¬ b = 0 by omega, hbL, ite_false, ite_true]
    omega
  by_cases aL' : a = 2 * m₁ + 1
  · subst aL'; simp at hb
  · simp only [a0, aL, aL', ite_false] at hb ⊢
    have ha' := h₂ (a - (2 * m₁ + 2)) (by omega)
    have := n₂ (a - (2 * m₁ + 2)) (b - (2 * m₁ + 2)) (by omega) (by omega) (by omega)
    simp only [show ¬ b = 0 by omega, show ¬ b < 2 * m₁ + 1 by omega,
      show ¬ b = 2 * m₁ + 1 by omega, ite_false]
    omega

theorem W_congr {N : ℕ} {g g' : ℕ → ℕ} (h : ∀ q, q < N → g q = g' q) : W N g = W N g' := by
  unfold W
  exact List.map_congr_left fun q hq => by rw [h q (List.mem_range.1 hq)]

theorem length_W (N : ℕ) (g : ℕ → ℕ) : (W N g).length = N := by simp [W]

theorem W_getElem {N : ℕ} {g : ℕ → ℕ} {q : ℕ} (h : q < (W N g).length) :
    (W N g)[q] = decide (q < g q) := by
  simp [W]

theorem W_getElem? {N : ℕ} {g : ℕ → ℕ} (q : ℕ) :
    (W N g)[q]? = if q < N then some (decide (q < g q)) else none := by
  unfold W
  split_ifs with h
  · simp [h]
  · simp; omega

theorem W_comb {m₁ m₂ : ℕ} {g₁ g₂ : ℕ → ℕ} (h₁ : PM (2 * m₁) g₁) (h₂ : PM (2 * m₂) g₂) :
    W (2 * (m₁ + m₂ + 1)) (comb m₁ g₁ g₂) =
      true :: W (2 * m₁) g₁ ++ false :: W (2 * m₂) g₂ := by
  refine List.ext_getElem? fun q => ?_
  rw [W_getElem?]
  by_cases hql : q < 2 * m₁ + 1
  · rw [List.getElem?_append_left (by simp [length_W]; omega)]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [comb]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [List.getElem?_cons_succ, W_getElem?]
    have := h₁ q' (by omega)
    simp [comb, hql, show q' < 2 * m₁ by omega, show q' + 1 < 2 * (m₁ + m₂ + 1) by omega]
  · rw [List.getElem?_append_right (by simp [length_W]; omega)]
    simp only [List.length_cons, length_W]
    by_cases hqe : q = 2 * m₁ + 1
    · subst hqe; simp [comb]; omega
    · rw [show q - (2 * m₁ + 1) = (q - (2 * m₁ + 2)) + 1 by omega, List.getElem?_cons_succ,
        W_getElem?]
      by_cases hqN : q < 2 * (m₁ + m₂ + 1)
      · have := h₂ (q - (2 * m₁ + 2)) (by omega)
        simp only [hqN, show q - (2 * m₁ + 2) < 2 * m₂ by omega, ite_true, Option.some.injEq,
          comb, show ¬ q = 0 by omega, hql, hqe, ite_false]
        simp only [decide_eq_decide]; omega
      · simp only [hqN, show ¬ q - (2 * m₁ + 2) < 2 * m₂ by omega, ite_false]

/-- Every word of `dyckWordsAux` is the word of a noncrossing perfect matching. -/
theorem exists_of_mem_dyckWordsAux : ∀ f m w, w ∈ dyckWordsAux f m →
    ∃ g, PM (2 * m) g ∧ NC (2 * m) g ∧ W (2 * m) g = w := by
  intro f
  induction f with
  | zero =>
    intro m w hw
    cases m with
    | zero =>
      simp [dyckWordsAux] at hw; subst hw
      exact ⟨id, fun y hy => by omega, fun a b ha => by omega, by simp [W]⟩
    | succ m => simp [dyckWordsAux] at hw
  | succ f ih =>
    intro m w hw
    cases m with
    | zero =>
      simp [dyckWordsAux] at hw; subst hw
      exact ⟨id, fun y hy => by omega, fun a b ha => by omega, by simp [W]⟩
    | succ k =>
      simp only [dyckWordsAux, List.mem_flatMap, List.mem_range, List.mem_map] at hw
      obtain ⟨i, hi, w₁, hw₁, w₂, hw₂, rfl⟩ := hw
      obtain ⟨g₁, p₁, n₁, rfl⟩ := ih _ _ hw₁
      obtain ⟨g₂, p₂, n₂, rfl⟩ := ih _ _ hw₂
      have e : k + 1 = (k - i) + i + 1 := by omega
      refine ⟨comb (k - i) g₁ g₂, ?_, ?_, ?_⟩ <;> rw [e]
      · exact comb_PM p₁ p₂
      · exact comb_NC p₁ p₂ n₁ n₂
      · exact W_comb p₁ p₂

/-- A finite set closed under an involution without fixed points has an even number of
elements. -/
theorem even_card_of_invol {S : Finset ℕ} {σ : ℕ → ℕ} (hS : ∀ x ∈ S, σ x ∈ S)
    (hfix : ∀ x ∈ S, σ x ≠ x) (hinv : ∀ x ∈ S, σ (σ x) = x) : Even S.card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x < σ x)
  have hB : S.filter (fun x => ¬ x < σ x) = (S.filter fun x => x < σ x).image σ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hy, hlt⟩
      have := hfix y hy
      exact ⟨σ y, ⟨hS y hy, by rw [hinv y hy]; omega⟩, hinv y hy⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨hS x hx, by rw [hinv x hx]; omega⟩
  have hinj : Set.InjOn σ (S.filter fun x => x < σ x) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 hx).1
    have hy' := (Finset.mem_filter.1 hy).1
    rw [← hinv x hx', ← hinv y hy', hxy]
  rw [hB, Finset.card_image_of_injOn hinj] at hsplit
  exact ⟨_, hsplit.symm⟩

theorem dyckWordsAux_fuel : ∀ f f' k, k ≤ f → k ≤ f' → dyckWordsAux f k = dyckWordsAux f' k := by
  intro f
  induction f with
  | zero =>
    intro f' k hk _
    obtain rfl : k = 0 := by omega
    cases f' <;> rfl
  | succ f ih =>
    intro f' k hk hk'
    cases k with
    | zero => cases f' <;> rfl
    | succ k =>
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [dyckWordsAux]
      refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_range] at hi
      rw [ih f'' (k - i) (by omega) (by omega)]
      refine List.flatMap_congr fun w₁ _ => ?_
      rw [ih f'' i (by omega) (by omega)]

theorem length_of_mem_dyckWordsAux {f m : ℕ} {w : List Bool} (hw : w ∈ dyckWordsAux f m) :
    w.length = 2 * m := by
  obtain ⟨g, -, -, rfl⟩ := exists_of_mem_dyckWordsAux f m w hw
  exact length_W _ _

/-- The word of every noncrossing perfect matching of `2m` points is in `dyckWordsAux m m`. -/
theorem W_mem_dyckWordsAux : ∀ m g, PM (2 * m) g → NC (2 * m) g → W (2 * m) g ∈ dyckWordsAux m m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g hg hnc
  cases m with
  | zero => simp [W, dyckWordsAux]
  | succ k =>
    have h0 := hg 0 (by omega)
    set L := g 0 with hL
    -- the points inside and outside the arc `(0, L)` are matched among themselves
    have hin : ∀ b, 0 < b → b < L → 0 < g b ∧ g b < L := fun b hb hbL =>
      hnc 0 b (by omega) hb hbL
    have hout : ∀ b, L < b → b < 2 * (k + 1) → L < g b := by
      intro b hb hbN
      have hgb := hg b hbN
      by_contra hcon
      have hgb0 : g b ≠ 0 := fun h => by rw [← h, hgb.2.2] at hL; omega
      have := hin (g b) (by omega) (by
        rcases Nat.lt_or_ge (g b) L with h | h
        · exact h
        · exfalso; have : g b = L := by omega
          rw [this, hL, h0.2.2] at hgb; omega)
      rw [hgb.2.2] at this; omega
    -- the inner block has an even number of points
    have heven : Even (Finset.Ico 1 L).card := even_card_of_invol (σ := g)
      (fun x hx => by
        rw [Finset.mem_Ico] at hx ⊢; have := hin x (by omega) (by omega); omega)
      (fun x hx => by rw [Finset.mem_Ico] at hx; exact (hg x (by omega)).2.1)
      (fun x hx => by rw [Finset.mem_Ico] at hx; exact (hg x (by omega)).2.2)
    rw [Nat.card_Ico] at heven
    obtain ⟨m₁, hm₁⟩ := heven
    have hLm : L = 2 * m₁ + 1 := by omega
    set m₂ := k - m₁ with hm₂
    have hk : k = m₁ + m₂ := by omega
    -- the inner and outer matchings
    set g₁ : ℕ → ℕ := fun q => g (q + 1) - 1 with hg₁
    set g₂ : ℕ → ℕ := fun q => g (q + (2 * m₁ + 2)) - (2 * m₁ + 2) with hg₂
    have p₁ : PM (2 * m₁) g₁ := by
      intro y hy
      have := hg (y + 1) (by omega)
      have := hin (y + 1) (by omega) (by omega)
      simp only [hg₁]
      refine ⟨by omega, by omega, ?_⟩
      rw [show g (y + 1) - 1 + 1 = g (y + 1) by omega]; omega
    have p₂ : PM (2 * m₂) g₂ := by
      intro y hy
      have := hg (y + (2 * m₁ + 2)) (by omega)
      have := hout (y + (2 * m₁ + 2)) (by omega) (by omega)
      simp only [hg₂]
      refine ⟨by omega, by omega, ?_⟩
      rw [show g (y + (2 * m₁ + 2)) - (2 * m₁ + 2) + (2 * m₁ + 2) = g (y + (2 * m₁ + 2)) by omega]
      omega
    have n₁ : NC (2 * m₁) g₁ := by
      intro a b ha hab hb
      simp only [hg₁] at hb ⊢
      have hga := hin (a + 1) (by omega) (by omega)
      have hga' := hg (a + 1) (by omega)
      have hgb := hin (b + 1) (by omega) (by omega)
      have := hnc (a + 1) (b + 1) (by omega) (by omega) (by omega)
      omega
    have n₂ : NC (2 * m₂) g₂ := by
      intro a b ha hab hb
      simp only [hg₂] at hb ⊢
      have hga := hout (a + (2 * m₁ + 2)) (by omega) (by omega)
      have hga' := hg (a + (2 * m₁ + 2)) (by omega)
      have hgb := hout (b + (2 * m₁ + 2)) (by omega) (by omega)
      have := hnc (a + (2 * m₁ + 2)) (b + (2 * m₁ + 2)) (by omega) (by omega) (by omega)
      omega
    have hW : W (2 * (k + 1)) g = true :: W (2 * m₁) g₁ ++ false :: W (2 * m₂) g₂ := by
      rw [← W_comb p₁ p₂, show k + 1 = m₁ + m₂ + 1 by omega]
      refine W_congr fun q hq => ?_
      unfold comb
      by_cases q0 : q = 0
      · subst q0; simp; omega
      by_cases qL : q < 2 * m₁ + 1
      · have := hin q (by omega) (by omega)
        simp only [q0, qL, ite_false, ite_true, hg₁]
        rw [show q - 1 + 1 = q by omega]; omega
      by_cases qL' : q = 2 * m₁ + 1
      · subst qL'; simp only [q0, ite_false, ite_true, lt_irrefl]
        rw [← hLm, hL, h0.2.2]
      · have := hout q (by omega) (by omega)
        simp only [q0, qL, qL', ite_false, hg₂]
        rw [show q - (2 * m₁ + 2) + (2 * m₁ + 2) = q by omega]; omega
    rw [hW]
    simp only [dyckWordsAux, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨m₂, by omega, W (2 * m₁) g₁, ?_, W (2 * m₂) g₂, ?_, rfl⟩
    · rw [show k - m₂ = m₁ by omega, dyckWordsAux_fuel k m₁ m₁ (by omega) le_rfl]
      exact ih m₁ (by omega) g₁ p₁ n₁
    · rw [dyckWordsAux_fuel k m₂ m₂ (by omega) le_rfl]
      exact ih m₂ (by omega) g₂ p₂ n₂

/-- The first arc of `U w₁ D w₂` ends after `w₁`. -/
theorem pf_arcs_cons_zero {f m₁ m₂ : ℕ} {w₁ w₂ : List Bool} (h₁ : w₁ ∈ dyckWordsAux f m₁)
    (h₂ : w₂ ∈ dyckWordsAux f m₂) :
    pf (arcs (true :: w₁ ++ false :: w₂)) 0 = 2 * m₁ + 1 := by
  obtain ⟨g₁, p₁, n₁, rfl⟩ := exists_of_mem_dyckWordsAux f m₁ w₁ h₁
  obtain ⟨g₂, p₂, n₂, rfl⟩ := exists_of_mem_dyckWordsAux f m₂ w₂ h₂
  rw [← W_comb p₁ p₂, pf_arcs_W (comb_PM p₁ p₂) (comb_NC p₁ p₂ n₁ n₂) (by omega)]
  simp [comb]

theorem nodup_dyckWordsAux : ∀ f m, (dyckWordsAux f m).Nodup := by
  intro f
  induction f with
  | zero => intro m; cases m <;> simp [dyckWordsAux]
  | succ f ih =>
    intro m
    cases m with
    | zero => simp [dyckWordsAux]
    | succ k =>
      simp only [dyckWordsAux]
      refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
      · refine List.nodup_flatMap.2 ⟨fun w₁ _ => (ih i).map fun w₂ w₂' h => ?_, ?_⟩
        · have := List.append_cancel_left h
          exact (List.cons.inj this).2
        · refine (ih (k - i)).pairwise_of_forall_ne fun w₁ hw₁ w₁' hw₁' hne => ?_
          show List.Disjoint _ _
          rw [List.disjoint_left]
          intro w hw hw'
          simp only [List.mem_map] at hw hw'
          obtain ⟨w₂, -, rfl⟩ := hw
          obtain ⟨w₂', -, h⟩ := hw'
          have hl : (true :: w₁').length = (true :: w₁).length := by
            simp [length_of_mem_dyckWordsAux hw₁, length_of_mem_dyckWordsAux hw₁']
          exact hne (List.cons.inj (List.append_inj h hl).1).2.symm
      · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
        show List.Disjoint _ _
        rw [List.disjoint_left]
        intro w hw hw'
        simp only [List.mem_flatMap, List.mem_map] at hw hw'
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
        obtain ⟨w₁', hw₁', w₂', hw₂', h⟩ := hw'
        have e1 := pf_arcs_cons_zero hw₁ hw₂
        have e2 := pf_arcs_cons_zero hw₁' hw₂'
        rw [h] at e2
        rw [List.mem_range] at hi hj
        omega

theorem nodup_dyckWords (n : ℕ) : (dyckWords n).Nodup := by
  unfold dyckWords
  exact (List.perm_insertionSort _ _).nodup_iff.2 (nodup_dyckWordsAux n n)

theorem mem_dyckWords {n : ℕ} {w : List Bool} : w ∈ dyckWords n ↔ w ∈ dyckWordsAux n n := by
  unfold dyckWords
  exact (List.perm_insertionSort _ _).mem_iff

/-! ### Stacking preserves planarity -/

/-- Counting the points of a set closed under the arcs of a noncrossing matching before a point:
the parity is the same at both ends of an arc outside the set. -/
theorem parity_arc {D : Finset ℕ} {pos τ : ℕ → ℕ} (hpos : ∀ x ∈ D, ∀ y ∈ D, pos x = pos y → x = y)
    (hτD : ∀ x ∈ D, τ x ∈ D) (hτfix : ∀ x ∈ D, τ x ≠ x) (hτinv : ∀ x ∈ D, τ (τ x) = x)
    (hnc : ∀ u ∈ D, ∀ z ∈ D, pos u < pos z → pos z < pos (τ u) →
      pos u < pos (τ z) ∧ pos (τ z) < pos (τ u))
    {P : ℕ → Prop} [DecidablePred P] (hP : ∀ x ∈ D, P x → P (τ x)) {u : ℕ} (hu : u ∈ D)
    (hPu : ¬ P u) :
    (∑ z ∈ D, if P z ∧ pos z < pos u then (1 : ZMod 2) else 0) =
      ∑ z ∈ D, if P z ∧ pos z < pos (τ u) then (1 : ZMod 2) else 0 := by
  classical
  have key : ∀ v ∈ D, ¬ P v → pos v < pos (τ v) →
      (∑ z ∈ D, if P z ∧ pos z < pos v then (1 : ZMod 2) else 0) =
        ∑ z ∈ D, if P z ∧ pos z < pos (τ v) then (1 : ZMod 2) else 0 := by
    intro v hv hPv hlt
    set S := D.filter (fun z => P z ∧ pos v < pos z ∧ pos z < pos (τ v)) with hSdef
    have hS : Even S.card := even_card_of_invol (σ := τ)
      (fun z hz => by
        rw [Finset.mem_filter] at hz ⊢
        obtain ⟨hzD, hPz, h1, h2⟩ := hz
        obtain ⟨k1, k2⟩ := hnc v hv z hzD h1 h2
        exact ⟨hτD z hzD, hP z hzD hPz, k1, k2⟩)
      (fun z hz => hτfix z (Finset.mem_filter.1 hz).1)
      (fun z hz => hτinv z (Finset.mem_filter.1 hz).1)
    have hsum : (∑ z ∈ D, if P z ∧ pos v < pos z ∧ pos z < pos (τ v) then (1 : ZMod 2) else 0) =
        0 := by
      rw [Finset.sum_boole, ← hSdef, ZMod.natCast_eq_zero_iff_even.2 hS]
    have hsplit : (∑ z ∈ D, if P z ∧ pos z < pos (τ v) then (1 : ZMod 2) else 0) =
        (∑ z ∈ D, if P z ∧ pos z < pos v then (1 : ZMod 2) else 0) +
          ∑ z ∈ D, if P z ∧ pos v < pos z ∧ pos z < pos (τ v) then (1 : ZMod 2) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      by_cases hzv : z = v
      · subst hzv; simp [hPv]
      · have hne : pos z ≠ pos v := fun h => hzv (hpos z hz v hv h)
        by_cases hPz : P z
        · by_cases h1 : pos z < pos v
          · simp [hPz, h1, show pos z < pos (τ v) by omega, show ¬ pos v < pos z by omega]
          · by_cases h2 : pos z < pos (τ v)
            · simp [hPz, h1, h2, show pos v < pos z by omega]
            · simp [hPz, h1, h2]
        · simp [hPz]
    rw [hsplit, hsum, add_zero]
  by_cases hlt : pos u < pos (τ u)
  · exact key u hu hPu hlt
  · have hne : pos u ≠ pos (τ u) := fun h => hτfix u hu (hpos _ (hτD u hu) _ hu h.symm)
    have h := key (τ u) (hτD u hu) (fun h => hPu (by
      have := hP _ (hτD u hu) h; rwa [hτinv u hu] at this)) (by rw [hτinv u hu]; omega)
    rw [hτinv u hu] at h
    exact h.symm

variable {n : ℕ}

theorem bnd_eq (x : ℕ) : boundary n x = if x < n then x else 3 * n - 1 - x := rfl

theorem bnd_lt {x : ℕ} (hx : x < 2 * n) : boundary n x < 2 * n := by
  rw [bnd_eq]; split_ifs <;> omega

theorem bnd_bnd {x : ℕ} (hx : x < 2 * n) : boundary n (boundary n x) = x := by
  simp only [bnd_eq]; split_ifs <;> omega

theorem bnd_inj {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) (h : boundary n x = boundary n y) :
    x = y := by
  rw [← bnd_bnd hx, h, bnd_bnd hy]

/-- The matching of the boundary positions of a diagram `d` on `n` strands. -/
def bm (n : ℕ) (d : List ℕ) (y : ℕ) : ℕ := boundary n (d.getD (boundary n y) 0)

/-- A diagram is planar when its matching of the boundary positions is noncrossing. -/
def Planar (n : ℕ) (d : List ℕ) : Prop := NC (2 * n) (bm n d)

section Counts

variable (n : ℕ) (P : ℕ → Prop) [DecidablePred P]

/-- The points of `P` among `0, …, 2n - 1` before the point `y` in the boundary order of the upper
diagram, counted modulo `2`. -/
def cU (y : ℕ) : ZMod 2 :=
  ∑ z ∈ Finset.range (2 * n), if P z ∧ boundary n z < boundary n y then 1 else 0

/-- The points of `P` among `n, …, 3n - 1` before the point `y` in the boundary order of the lower
diagram, counted modulo `2`. -/
def cL (y : ℕ) : ZMod 2 :=
  ∑ z ∈ Finset.Ico n (3 * n), if P z ∧ boundary n (z - n) < boundary n (y - n) then 1 else 0

/-- The points of `P` among `0, …, 2n - 1`, counted modulo `2`. -/
def cT : ZMod 2 := ∑ z ∈ Finset.range (2 * n), if P z then 1 else 0

variable {n P}

theorem range_split (f : ℕ → ZMod 2) :
    ∑ z ∈ Finset.range (2 * n), f z = ∑ z ∈ Finset.range n, f z + ∑ z ∈ Finset.Ico n (2 * n), f z := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.sum_Ico_consecutive _ (Nat.zero_le n) (by omega)]

theorem Ico_split (f : ℕ → ZMod 2) :
    ∑ z ∈ Finset.Ico n (3 * n), f z =
      ∑ z ∈ Finset.Ico n (2 * n), f z + ∑ z ∈ Finset.Ico (2 * n) (3 * n), f z := by
  rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]

/-- At a middle point outside `P`, the two counts add up to the total count. -/
theorem cU_add_cL {y : ℕ} (hy1 : n ≤ y) (hy2 : y < 2 * n) (hPy : ¬ P y) :
    cU n P y + cL n P y = cT n P := by
  unfold cU cL cT
  rw [range_split, range_split, Ico_split]
  have e1 : ∑ z ∈ Finset.range n, (if P z ∧ boundary n z < boundary n y then (1 : ZMod 2) else 0) =
      ∑ z ∈ Finset.range n, if P z then 1 else 0 :=
    Finset.sum_congr rfl fun z hz => by
      rw [Finset.mem_range] at hz
      have : boundary n z < boundary n y := by simp only [bnd_eq]; split_ifs <;> omega
      simp [this]
  have e2 : ∑ z ∈ Finset.Ico (2 * n) (3 * n),
      (if P z ∧ boundary n (z - n) < boundary n (y - n) then (1 : ZMod 2) else 0) = 0 :=
    Finset.sum_eq_zero fun z hz => by
      rw [Finset.mem_Ico] at hz
      have : ¬ boundary n (z - n) < boundary n (y - n) := by simp only [bnd_eq]; split_ifs <;> omega
      simp [this]
  rw [e1, e2, add_zero, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_Ico] at hz
  by_cases hzy : z = y
  · subst hzy; simp [hPy]
  · have h1 : boundary n z < boundary n y ↔ y < z := by simp only [bnd_eq]; split_ifs <;> omega
    have h2 : boundary n (z - n) < boundary n (y - n) ↔ z < y := by
      simp only [bnd_eq]; split_ifs <;> omega
    by_cases hPz : P z
    · rcases Nat.lt_or_gt_of_ne hzy with h | h
      · simp [hPz, h1, h2, h, show ¬ y < z by omega]
      · simp [hPz, h1, h2, h, show ¬ z < y by omega]
    · simp [hPz]

theorem sum_two {a sa : ℕ} (hne : a ≠ sa) (s : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ z ∈ s, if (z = a ∨ z = sa) ∧ Q z then (1 : ZMod 2) else 0) =
      (if a ∈ s ∧ Q a then 1 else 0) + (if sa ∈ s ∧ Q sa then 1 else 0) := by
  have : ∀ z, (if (z = a ∨ z = sa) ∧ Q z then (1 : ZMod 2) else 0) =
      (if a = z then (if Q a then 1 else 0) else 0) + (if sa = z then (if Q sa then 1 else 0) else 0) := by
    intro z
    by_cases ha : z = a
    · subst ha; simp [hne, Ne.symm hne]
    · by_cases hsa : z = sa
      · subst hsa; simp [hne, Ne.symm hne]
      · simp [ha, hsa, Ne.symm ha, Ne.symm hsa]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq]
  congr 1 <;> split_ifs <;> simp_all

/-- At a top point outside `P`, when the top points of `P` are `a` and `sa`, the count is the number
of these before the point. -/
theorem cU_top {x a sa : ℕ} (hx : x < n) (hne : a ≠ sa) (ha : a < 2 * n) (hsa : sa < 2 * n)
    (hPt : ∀ z, z < n → (P z ↔ z = a ∨ z = sa)) :
    cU n P x = (if boundary n a < boundary n x then 1 else 0) +
      (if boundary n sa < boundary n x then 1 else 0) := by
  unfold cU
  rw [range_split]
  have e2 : ∑ z ∈ Finset.Ico n (2 * n),
      (if P z ∧ boundary n z < boundary n x then (1 : ZMod 2) else 0) = 0 :=
    Finset.sum_eq_zero fun z hz => by
      rw [Finset.mem_Ico] at hz
      have : ¬ boundary n z < boundary n x := by simp only [bnd_eq]; split_ifs <;> omega
      simp [this]
  rw [e2, add_zero]
  rw [Finset.sum_congr rfl (g := fun z => if (z = a ∨ z = sa) ∧ boundary n z < boundary n x then
    (1 : ZMod 2) else 0) fun z hz => by simp only [hPt z (Finset.mem_range.1 hz)], sum_two hne]
  congr 1
  · by_cases han : a < n
    · simp [han]
    · have : ¬ boundary n a < boundary n x := by simp only [bnd_eq]; split_ifs; omega
      simp [han, this]
  · by_cases han : sa < n
    · simp [han]
    · have : ¬ boundary n sa < boundary n x := by simp only [bnd_eq]; split_ifs; omega
      simp [han, this]

/-- At a bottom point outside `P`, when the outer points of `P` are `a` and `sa` (as points of the
stacked diagram) and the total count is even, the count is the number of these before the
point. -/
theorem cL_bottom {x a sa : ℕ} (hx1 : n ≤ x) (hx2 : x < 2 * n) (hne : a ≠ sa) (ha : a < 2 * n)
    (hsa : sa < 2 * n) (hPt : ∀ z, z < n → (P z ↔ z = a ∨ z = sa))
    (hPb : ∀ z, 2 * n ≤ z → z < 3 * n → (P z ↔ z - n = a ∨ z - n = sa)) (hT : cT n P = 0) :
    cL n P (x + n) = (if boundary n a < boundary n x then 1 else 0) +
      (if boundary n sa < boundary n x then 1 else 0) := by
  unfold cL
  rw [Ico_split, Nat.add_sub_cancel]
  have e1 : ∑ z ∈ Finset.Ico n (2 * n),
      (if P z ∧ boundary n (z - n) < boundary n x then (1 : ZMod 2) else 0) =
      ∑ z ∈ Finset.Ico n (2 * n), if P z then 1 else 0 :=
    Finset.sum_congr rfl fun z hz => by
      rw [Finset.mem_Ico] at hz
      have : boundary n (z - n) < boundary n x := by simp only [bnd_eq]; split_ifs <;> omega
      simp [this]
  have e2 : ∑ z ∈ Finset.Ico (2 * n) (3 * n),
      (if P z ∧ boundary n (z - n) < boundary n x then (1 : ZMod 2) else 0) =
      (if n ≤ a ∧ x < a then 1 else 0) + (if n ≤ sa ∧ x < sa then 1 else 0) := by
    rw [Finset.sum_congr rfl (g := fun z => if (z = a + n ∨ z = sa + n) ∧ x + n < z then
      (1 : ZMod 2) else 0) fun z hz => by
        rw [Finset.mem_Ico] at hz
        have h1 : boundary n (z - n) < boundary n x ↔ x + n < z := by
          simp only [bnd_eq]; split_ifs <;> omega
        simp only [hPb z hz.1 hz.2, h1]
        congr 1; apply propext; omega,
      sum_two (by omega)]
    congr 1
    · by_cases han : n ≤ a
      · simp [han, Finset.mem_Ico, show 2 * n ≤ a + n by omega, show a + n < 3 * n by omega]
      · simp [han, Finset.mem_Ico, show ¬ 2 * n ≤ a + n by omega]
    · by_cases han : n ≤ sa
      · simp [han, Finset.mem_Ico, show 2 * n ≤ sa + n by omega, show sa + n < 3 * n by omega]
      · simp [han, Finset.mem_Ico, show ¬ 2 * n ≤ sa + n by omega]
  have htop : ∑ z ∈ Finset.range n, (if P z then (1 : ZMod 2) else 0) =
      (if a < n then 1 else 0) + (if sa < n then 1 else 0) := by
    rw [Finset.sum_congr rfl (g := fun z => if (z = a ∨ z = sa) ∧ True then (1 : ZMod 2) else 0)
      fun z hz => by simp only [hPt z (Finset.mem_range.1 hz), and_true], sum_two hne]
    simp [Finset.mem_range]
  have hmid : ∑ z ∈ Finset.Ico n (2 * n), (if P z then (1 : ZMod 2) else 0) =
      (if a < n then 1 else 0) + (if sa < n then 1 else 0) := by
    have := hT
    unfold cT at this
    rw [range_split, htop] at this
    have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
    calc _ = ((if a < n then (1 : ZMod 2) else 0) + (if sa < n then 1 else 0)) +
          (((if a < n then (1 : ZMod 2) else 0) + (if sa < n then 1 else 0)) +
            ∑ z ∈ Finset.Ico n (2 * n), (if P z then (1 : ZMod 2) else 0)) := by
          rw [← add_assoc, h2, zero_add]
      _ = _ := by rw [this, add_zero]
  rw [e1, e2, hmid]
  have ha' : (if boundary n a < boundary n x then (1 : ZMod 2) else 0) =
      (if a < n then 1 else 0) + (if n ≤ a ∧ x < a then 1 else 0) := by
    by_cases han : a < n
    · have : boundary n a < boundary n x := by simp only [bnd_eq]; split_ifs <;> omega
      simp [han, this, show ¬ n ≤ a by omega]
    · have : boundary n a < boundary n x ↔ x < a := by simp only [bnd_eq]; split_ifs <;> omega
      simp [han, this, show n ≤ a by omega]
  have hsa' : (if boundary n sa < boundary n x then (1 : ZMod 2) else 0) =
      (if sa < n then 1 else 0) + (if n ≤ sa ∧ x < sa then 1 else 0) := by
    by_cases han : sa < n
    · have : boundary n sa < boundary n x := by simp only [bnd_eq]; split_ifs <;> omega
      simp [han, this, show ¬ n ≤ sa by omega]
    · have : boundary n sa < boundary n x ↔ x < sa := by simp only [bnd_eq]; split_ifs <;> omega
      simp [han, this, show n ≤ sa by omega]
  rw [ha', hsa']
  ring

end Counts

section Planar

variable {n : ℕ} {d₁ d₂ : List ℕ}

theorem bm_bnd_up {p : ℕ} (hp : p < 2 * n) :
    bm n d₁ (boundary n p) = boundary n (up n d₁ p) := by
  unfold bm up; rw [bnd_bnd hp]; simp [hp]

theorem bm_bnd_down {p : ℕ} (hp1 : n ≤ p) (hp2 : p < 3 * n) :
    bm n d₂ (boundary n (p - n)) = boundary n (down n d₂ p - n) := by
  unfold bm down; rw [bnd_bnd (by omega)]; simp [hp1, hp2]

/-- Stacking two planar perfect matchings gives a planar perfect matching: a strand `Q` disjoint from
a strand `P` has its two ends on the same side of `P`, since the parity of the number of points of
`P` before a point does not change along `Q`. -/
theorem planar_stack (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) (p₁ : Planar n d₁)
    (p₂ : Planar n d₂) : Planar n (TemperleyLiebAlgebras.stack n d₁ d₂) := by
  classical
  intro A B hA hAB hB
  have hS := stack_isMatching h₁ h₂
  have hbmS : ∀ X, bm n (TemperleyLiebAlgebras.stack n d₁ d₂) X =
      boundary n ((TemperleyLiebAlgebras.stack n d₁ d₂).getD (boundary n X) 0) := fun X => rfl
  simp only [hbmS] at hB ⊢
  have ha : boundary n A < 2 * n := bnd_lt hA
  have hAa : boundary n (boundary n A) = A := bnd_bnd hA
  have hsa_eq := stack_getD (d₁ := d₁) (d₂ := d₂) ha
  obtain ⟨hsa, hsane, hclsa⟩ := follow_spec h₁ h₂ ha
  generalize boundary n A = a at ha hAa hsa_eq hsa hsane hclsa hB ⊢
  obtain ⟨sa, hsadef⟩ : ∃ sa, TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) (decide (a < n)) a =
    sa := ⟨_, rfl⟩
  rw [hsadef] at hsa hsane hclsa hsa_eq
  rw [hsa_eq] at hB ⊢
  have hGA : boundary n sa < 2 * n := bnd_lt hsa
  have hB2 : B < 2 * n := by omega
  have hb : boundary n B < 2 * n := bnd_lt hB2
  have hBb : boundary n (boundary n B) = B := bnd_bnd hB2
  have hsb_eq := stack_getD (d₁ := d₁) (d₂ := d₂) hb
  obtain ⟨hsb, hsbne, hclsb⟩ := follow_spec h₁ h₂ hb
  generalize boundary n B = b at hb hBb hsb_eq hsb hsbne hclsb ⊢
  obtain ⟨sb, hsbdef⟩ : ∃ sb, TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) (decide (b < n)) b =
    sb := ⟨_, rfl⟩
  rw [hsbdef] at hsb hsbne hclsb hsb_eq
  rw [hsb_eq]
  have hba : b ≠ a := fun h => by rw [h, hAa] at hBb; omega
  have hbsa : b ≠ sa := fun h => by rw [h] at hBb; omega
  set c := conn3 n (mlayer n d₁) (mlayer n d₂) with hc
  set P : ℕ → Prop := fun z => c (outer n a) z with hPdef
  have hPout : ∀ y, y < 2 * n → (P (outer n y) ↔ y = a ∨ y = sa) := hclsa
  have hPb : ¬ P (outer n b) := fun h => by
    rcases (hPout b hb).1 h with h | h
    · exact hba h
    · exact hbsa h
  have hP3 : ∀ z, P z → z < 3 * n := fun z hz => by
    rcases conn3_lt hz with h | ⟨-, h⟩
    · rw [← h]; exact outer_lt ha
    · exact h
  have hPup : ∀ z, P z → P (up n d₁ z) := fun z hz => hz.trans (conn3_up h₁ z)
  have hPdown : ∀ z, P z → P (down n d₂ z) := fun z hz => hz.trans (conn3_down h₂ (hP3 z hz))
  -- the total count is even
  have hT : cT n P = 0 := by
    unfold cT
    rw [Finset.sum_boole]
    refine ZMod.natCast_eq_zero_iff_even.2 (even_card_of_invol (σ := up n d₁) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_))
    · rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨up_lt h₁ hx.1, hPup x hx.2⟩
    · exact up_ne h₁ (Finset.mem_range.1 (Finset.mem_filter.1 hx).1)
    · exact up_up h₁ x
  -- the count of the upper diagram is the same at both ends of its arcs
  have hF1 : ∀ y, y < 2 * n → ¬ P y → cU n P y = cU n P (up n d₁ y) := by
    intro y hy hPy
    refine parity_arc (D := Finset.range (2 * n)) (pos := boundary n) (τ := up n d₁)
      (fun x hx y hy h => bnd_inj (Finset.mem_range.1 hx) (Finset.mem_range.1 hy) h)
      (fun x hx => Finset.mem_range.2 (up_lt h₁ (Finset.mem_range.1 hx)))
      (fun x hx => up_ne h₁ (Finset.mem_range.1 hx)) (fun x _ => up_up h₁ x)
      (fun u hu z hz h1 h2 => ?_) (fun x _ hx => hPup x hx) (Finset.mem_range.2 hy) hPy
    rw [Finset.mem_range] at hu hz
    have := p₁ (boundary n u) (boundary n z) (bnd_lt hu) h1 (by rw [bm_bnd_up hu]; exact h2)
    rwa [bm_bnd_up hu, bm_bnd_up hz] at this
  -- the count of the lower diagram is the same at both ends of its arcs
  have hF2 : ∀ y, n ≤ y → y < 3 * n → ¬ P y → cL n P y = cL n P (down n d₂ y) := by
    intro y hy1 hy2 hPy
    refine parity_arc (D := Finset.Ico n (3 * n)) (pos := fun z => boundary n (z - n))
      (τ := down n d₂) (fun x hx y hy h => ?_)
      (fun x hx => by rw [Finset.mem_Ico] at hx ⊢; exact down_mem h₂ hx)
      (fun x hx => down_ne h₂ (Finset.mem_Ico.1 hx)) (fun x _ => down_down h₂ x)
      (fun u hu z hz h1 h2 => ?_) (fun x _ hx => hPdown x hx) (Finset.mem_Ico.2 ⟨hy1, hy2⟩) hPy
    · rw [Finset.mem_Ico] at hx hy
      have := bnd_inj (n := n) (by omega) (by omega) h; omega
    · rw [Finset.mem_Ico] at hu hz
      have := p₂ (boundary n (u - n)) (boundary n (z - n)) (bnd_lt (by omega)) h1
        (by rw [bm_bnd_down hu.1 hu.2]; exact h2)
      rwa [bm_bnd_down hu.1 hu.2, bm_bnd_down hz.1 hz.2] at this
  -- on the middle row the two counts agree
  have hF3 : ∀ y, n ≤ y → y < 2 * n → ¬ P y → cU n P y = cL n P y := by
    intro y hy1 hy2 hPy
    have := cU_add_cL hy1 hy2 hPy
    rw [hT] at this
    have h2 : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
    exact h2 _ _ this
  -- the side of a point
  let side : ℕ → ZMod 2 := fun y => if y < 2 * n then cU n P y else cL n P y
  have hF4 : ∀ q, c (outer n b) q → ¬ P q ∧ side q = side (outer n b) := by
    intro q hq
    induction hq with
    | refl => exact ⟨hPb, rfl⟩
    | @tail q r hq hqr ih =>
      obtain ⟨hPq, hsq⟩ := ih
      have hq3 : q < 3 * n := by
        rcases conn3_lt hq with h | ⟨-, h⟩
        · rw [← h]; exact outer_lt hb
        · exact h
      refine ⟨fun hPr => hPq (hPr.trans (.single (link3_symm hqr))), ?_⟩
      rw [← hsq]
      rcases link3_mlayer h₁ h₂ hqr with rfl | rfl | rfl
      · rfl
      · by_cases hq2 : q < 2 * n
        · have hr2 := up_lt h₁ hq2
          simp only [side, hq2, hr2, ite_true]
          exact (hF1 q hq2 hPq).symm
        · rw [up_of_ge (by omega)]
      · by_cases hqn : n ≤ q
        · have hr := down_mem h₂ ⟨hqn, hq3⟩
          have hPr : ¬ P (down n d₂ q) := fun h => hPq (by
            have := hPdown _ h; rwa [down_down h₂] at this)
          have e1 : side q = cL n P q := by
            simp only [side]; split_ifs with h
            · exact hF3 q hqn h hPq
            · rfl
          have e2 : side (down n d₂ q) = cL n P (down n d₂ q) := by
            simp only [side]; split_ifs with h
            · exact hF3 _ hr.1 h hPr
            · rfl
          rw [e1, e2, hF2 q hqn hq3 hPq]
        · rw [down_of_lt (by omega)]
  -- at an outer point, the side counts the ends of `P` before it
  have hF5 : ∀ x, x < 2 * n → ¬ P (outer n x) → side (outer n x) =
      (if boundary n a < boundary n x then 1 else 0) +
        (if boundary n sa < boundary n x then 1 else 0) := by
    intro x hx hPx
    have hPt : ∀ z, z < n → (P z ↔ z = a ∨ z = sa) := fun z hz => by
      have := hPout z (by omega)
      rwa [show outer n z = z by simp [outer, hz]] at this
    by_cases hxn : x < n
    · have : outer n x = x := by simp [outer, hxn]
      simp only [side, this, show x < 2 * n by omega, ite_true]
      exact cU_top hxn (Ne.symm hsane) ha hsa hPt
    · have : outer n x = x + n := by simp [outer, hxn]
      simp only [side, this, show ¬ x + n < 2 * n by omega, ite_false]
      refine cL_bottom (by omega) hx (Ne.symm hsane) ha hsa hPt (fun z hz1 hz2 => ?_) hT
      have := hPout (z - n) (by omega)
      rwa [show outer n (z - n) = z by unfold outer; split_ifs <;> omega] at this
  -- the ends of the strand from `b`
  have hcb : c (outer n b) (outer n sb) := (hclsb sb hsb).2 (Or.inr rfl)
  obtain ⟨hPsb, hside⟩ := hF4 _ hcb
  rw [hF5 sb hsb hPsb, hF5 b hb hPb, hAa, hBb] at hside
  have hAB' : (if A < B then (1 : ZMod 2) else 0) = 1 := by simp [hAB]
  have hGB : (if boundary n sa < B then (1 : ZMod 2) else 0) = 0 := by simp; omega
  rw [hAB', hGB, add_zero] at hside
  have hsbsa : sb ≠ sa := fun h => by
    have e1 := (hS b hb).2.2
    have e2 := (hS a ha).2.2
    rw [hsb_eq] at e1
    rw [hsa_eq] at e2
    rw [h, e2] at e1
    exact hba e1.symm
  have hX : boundary n sb ≠ boundary n sa := fun h => hsbsa (bnd_inj hsb hsa h)
  by_cases h1 : A < boundary n sb
  · by_cases h2 : boundary n sa < boundary n sb
    · simp only [h1, h2, ite_true] at hside
      exact absurd hside (by decide)
    · exact ⟨h1, by omega⟩
  · by_cases h2 : boundary n sa < boundary n sb
    · exfalso; omega
    · simp only [h1, h2, ite_false, add_zero] at hside
      exact absurd hside (by decide)

end Planar

/-! ### The Temperley-Lieb diagrams -/

section Diagrams

variable {n : ℕ}

/-- The Dyck word of a diagram on `n` strands, read off its matching of the boundary positions. -/
def word (n : ℕ) (d : List ℕ) : List Bool := W (2 * n) (bm n d)

theorem NC_congr {N : ℕ} {g g' : ℕ → ℕ} (hpm : PM N g) (h : NC N g)
    (hg : ∀ y, y < N → g' y = g y) : NC N g' := by
  intro a b ha hab hb
  rw [hg a ha] at hb ⊢
  have hbN : b < N := by have := (hpm a ha).1; omega
  rw [hg b hbN]
  exact h a b ha hab hb

theorem length_diagramOfWord (w : List Bool) : (diagramOfWord n w).length = 2 * n := by
  simp [diagramOfWord]

theorem diagramOfWord_getD (w : List Bool) {x : ℕ} (hx : x < 2 * n) :
    (diagramOfWord n w).getD x 0 = boundary n (pf (arcs w) (boundary n x)) := by
  unfold diagramOfWord
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]
  simp only [List.getElem_map, List.getElem_range]
  unfold pf
  cases (arcs w).find? (fun a => decide (a.1 = boundary n x ∨ a.2 = boundary n x)) with
  | none => exact (bnd_bnd hx).symm
  | some e => rfl

theorem bm_lt {d : List ℕ} (hd : IsMatching n d) {y : ℕ} (hy : y < 2 * n) : bm n d y < 2 * n :=
  bnd_lt (hd _ (bnd_lt hy)).1

theorem bm_PM {d : List ℕ} (hd : IsMatching n d) : PM (2 * n) (bm n d) := by
  intro y hy
  have hb := bnd_lt (n := n) hy
  obtain ⟨h1, h2, h3⟩ := hd _ hb
  refine ⟨bnd_lt h1, fun h => h2 ?_, ?_⟩
  · have := congrArg (boundary n) h
    unfold bm at this
    rwa [bnd_bnd h1] at this
  · unfold bm; rw [bnd_bnd h1, h3, bnd_bnd hy]

/-- The diagram of a word of `dyckWordsAux` is a planar perfect matching, and its word is the
word. -/
theorem diagramOfWord_spec {w : List Bool} (hw : w ∈ dyckWordsAux n n) :
    diagramOfWord n w ∈ BrauerAlgebras.diagrams n ∧ Planar n (diagramOfWord n w) ∧
      word n (diagramOfWord n w) = w := by
  obtain ⟨g, hg, hnc, rfl⟩ := exists_of_mem_dyckWordsAux n n w hw
  have hpf : ∀ y, y < 2 * n → pf (arcs (W (2 * n) g)) y = g y := fun y hy => pf_arcs_W hg hnc hy
  have hget : ∀ x, x < 2 * n → (diagramOfWord n (W (2 * n) g)).getD x 0 =
      boundary n (g (boundary n x)) := fun x hx => by
    rw [diagramOfWord_getD _ hx, hpf _ (bnd_lt hx)]
  have hbm : ∀ y, y < 2 * n → bm n (diagramOfWord n (W (2 * n) g)) y = g y := fun y hy => by
    unfold bm; rw [hget _ (bnd_lt hy), bnd_bnd hy, bnd_bnd (hg y hy).1]
  refine ⟨mem_diagrams.2 ⟨length_diagramOfWord _, fun x hx => ?_⟩,
    NC_congr hg hnc hbm, W_congr hbm⟩
  have hb := bnd_lt (n := n) hx
  obtain ⟨h1, h2, h3⟩ := hg _ hb
  rw [hget x hx]
  refine ⟨bnd_lt h1, fun h => h2 ?_, ?_⟩
  · have := congrArg (boundary n) h
    rwa [bnd_bnd h1] at this
  · rw [hget _ (bnd_lt h1), bnd_bnd h1, h3, bnd_bnd hx]

/-- Every planar perfect matching is the diagram of its word, which is a word of `dyckWords n`. -/
theorem word_spec {d : List ℕ} (hd : d ∈ BrauerAlgebras.diagrams n) (hp : Planar n d) :
    word n d ∈ dyckWords n ∧ diagramOfWord n (word n d) = d := by
  obtain ⟨hl, hm⟩ := mem_diagrams.1 hd
  have hg := bm_PM hm
  refine ⟨mem_dyckWords.2 (W_mem_dyckWordsAux n _ hg hp), List.ext_getElem (by
    rw [length_diagramOfWord, hl]) fun x h1 h2 => ?_⟩
  have hx : x < 2 * n := by rwa [length_diagramOfWord] at h1
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, diagramOfWord_getD _ hx]
  unfold word
  rw [pf_arcs_W hg hp (bnd_lt hx)]
  unfold bm
  rw [bnd_bnd hx, bnd_bnd (hm x hx).1]

theorem tl_diagram_spec {a : ℕ} (ha : a < (dyckWords n).length) :
    TemperleyLiebAlgebras.diagram n a ∈ BrauerAlgebras.diagrams n ∧
      Planar n (TemperleyLiebAlgebras.diagram n a) ∧
      word n (TemperleyLiebAlgebras.diagram n a) = (dyckWords n)[a] := by
  unfold TemperleyLiebAlgebras.diagram
  rw [List.getD_eq_getElem _ _ ha]
  exact diagramOfWord_spec (mem_dyckWords.1 (List.getElem_mem ha))

theorem tl_diagram_word {d : List ℕ} (hd : d ∈ BrauerAlgebras.diagrams n) (hp : Planar n d) :
    TemperleyLiebAlgebras.diagram n ((dyckWords n).idxOf (word n d)) = d := by
  obtain ⟨hw, hdw⟩ := word_spec hd hp
  unfold TemperleyLiebAlgebras.diagram
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hw), List.getElem_idxOf, hdw]

theorem tl_idxOf_word {a : ℕ} (ha : a < (dyckWords n).length) :
    (dyckWords n).idxOf (word n (TemperleyLiebAlgebras.diagram n a)) = a := by
  rw [(tl_diagram_spec ha).2.2]
  exact (nodup_dyckWords n).idxOf_getElem a ha

theorem tl_diagram_inj {a b : ℕ} (ha : a < (dyckWords n).length) (hb : b < (dyckWords n).length)
    (h : TemperleyLiebAlgebras.diagram n a = TemperleyLiebAlgebras.diagram n b) : a = b := by
  rw [← tl_idxOf_word ha, ← tl_idxOf_word hb, h]

/-- The identity matching is planar: its arcs are nested. -/
theorem planar_idM : Planar n (idM n) := by
  have hbm : ∀ y, y < 2 * n → bm n (idM n) y = 2 * n - 1 - y := by
    intro y hy
    unfold bm
    rw [idM_getD (bnd_lt hy)]
    simp only [bnd_eq]; split_ifs <;> omega
  refine NC_congr (g := fun y => 2 * n - 1 - y)
    (fun y hy => by beta_reduce; exact ⟨by omega, by omega, by omega⟩)
    (fun a b ha hab hb => by beta_reduce at hb ⊢; exact ⟨by omega, by omega⟩) hbm

end Diagrams

/-! ### Associativity and the identity -/

section Algebra

theorem stack_spec {n : ℕ} {a b : ℕ} (ha : a < (dyckWords n).length) (hb : b < (dyckWords n).length) :
    TemperleyLiebAlgebras.stack n (TemperleyLiebAlgebras.diagram n a)
        (TemperleyLiebAlgebras.diagram n b) ∈ BrauerAlgebras.diagrams n ∧
      Planar n (TemperleyLiebAlgebras.stack n (TemperleyLiebAlgebras.diagram n a)
        (TemperleyLiebAlgebras.diagram n b)) := by
  obtain ⟨hA, pA, -⟩ := tl_diagram_spec ha
  obtain ⟨hB, pB, -⟩ := tl_diagram_spec hb
  exact ⟨stack_mem hA hB, planar_stack (mem_diagrams.1 hA).2 (mem_diagrams.1 hB).2 pA pB⟩

open DiagramAlgebras in
/-- The Temperley-Lieb algebra `TL_n(δ)` is associative for every `n`, every field `F`, and every
`δ ∈ F`: the planar diagrams are closed under stacking, which is associative on perfect matchings,
and the numbers of closed loops satisfy the cocycle law. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] (δ : F) :
    IsAssociative (TemperleyLiebAlgebras n F δ) := by
  have hl := length_dyckWords n
  refine isAssociative_of_diagramTable δ (TemperleyLiebAlgebras.diagram n)
    (TemperleyLiebAlgebras.stack n) (TemperleyLiebAlgebras.loops n)
    (fun a b => (dyckWords n).idxOf (word n (TemperleyLiebAlgebras.stack n
      (TemperleyLiebAlgebras.diagram n a) (TemperleyLiebAlgebras.diagram n b))))
    (fun a b => TemperleyLiebAlgebras.loops n (TemperleyLiebAlgebras.diagram n a)
      (TemperleyLiebAlgebras.diagram n b)) (fun a b c => rfl) (fun a ha b hb => ?_)
    (fun a ha b hb h => tl_diagram_inj (by rwa [hl]) (by rwa [hl]) h) (fun a ha b hb c hc => ?_)
  · obtain ⟨hst, pst⟩ := stack_spec (n := n) (by rwa [hl] : a < _) (by rwa [hl] : b < _)
    exact ⟨(tl_diagram_word hst pst).symm, rfl, by
      rw [← hl]; exact List.idxOf_lt_length_of_mem (word_spec hst pst).1⟩
  · have ha' : a < (dyckWords n).length := by rwa [hl]
    have hb' : b < (dyckWords n).length := by rwa [hl]
    have hc' : c < (dyckWords n).length := by rwa [hl]
    obtain ⟨hab, pab⟩ := stack_spec ha' hb'
    obtain ⟨hbc, pbc⟩ := stack_spec hb' hc'
    rw [tl_diagram_word hab pab, tl_diagram_word hbc pbc]
    obtain ⟨hA, -, -⟩ := tl_diagram_spec ha'
    obtain ⟨hB, -, -⟩ := tl_diagram_spec hb'
    obtain ⟨hC, -, -⟩ := tl_diagram_spec hc'
    exact ⟨by rw [stack_assoc hA hB hC], loops_cocycle hA hB hC⟩

open DiagramAlgebras in
/-- The Temperley-Lieb algebra `TL_n(δ)` is unital for every `n`, every field `F`, and every
`δ ∈ F`: the diagram of `n` vertical strands is the identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Properties.IsUnital (TemperleyLiebAlgebras n F δ) := by
  have hl := length_dyckWords n
  refine isUnital_of_diagramTable δ (TemperleyLiebAlgebras.diagram n)
    (TemperleyLiebAlgebras.stack n) (TemperleyLiebAlgebras.loops n)
    (fun a b => (dyckWords n).idxOf (word n (TemperleyLiebAlgebras.stack n
      (TemperleyLiebAlgebras.diagram n a) (TemperleyLiebAlgebras.diagram n b))))
    (fun a b => TemperleyLiebAlgebras.loops n (TemperleyLiebAlgebras.diagram n a)
      (TemperleyLiebAlgebras.diagram n b)) (fun a b c => rfl) (fun a ha b hb => ?_)
    (fun a ha b hb h => tl_diagram_inj (by rwa [hl]) (by rwa [hl]) h)
    ((dyckWords n).idxOf (word n (idM n)))
    (by rw [← hl]; exact List.idxOf_lt_length_of_mem (word_spec idM_mem planar_idM).1)
    (fun a ha => ?_)
  · obtain ⟨hst, pst⟩ := stack_spec (n := n) (by rwa [hl] : a < _) (by rwa [hl] : b < _)
    exact ⟨(tl_diagram_word hst pst).symm, rfl, by
      rw [← hl]; exact List.idxOf_lt_length_of_mem (word_spec hst pst).1⟩
  · have ha' : a < (dyckWords n).length := by rwa [hl]
    obtain ⟨hA, -, -⟩ := tl_diagram_spec ha'
    rw [tl_diagram_word idM_mem planar_idM, stack_idM_left hA, stack_idM_right hA,
      tl_idxOf_word ha']
    exact ⟨rfl, rfl, loops_idM_left hA, loops_idM_right hA⟩

end Algebra

end Catalogue.Properties.TemperleyLiebStacking
