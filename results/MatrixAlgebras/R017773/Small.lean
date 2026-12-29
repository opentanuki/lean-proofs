import MatrixAlgebras.R017773.Split
import MatrixAlgebras.R017773.AtomGraph

/-!
Bounding the number of atoms using first rank sums.

The inputs are one atom and the predicted counts of the shortened stationary
groups in the two neighbouring orientations. No plane bound is needed here.
-/

namespace MatrixAlgebras.R017773.Small

open MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.AtomGraph Finset Matrix OpenTanuki

variable {K : Type*} [Field K] {r : ℕ}

abbrev Support (r : ℕ) := Finset (Fin r)

/-- The numerical and support information needed from a projected decomposition.
The family contains all shortened supports of the target part. Each of its
two-element groups must be the shortening of an atom. -/
structure Stationary (S : Support r) (Y : AtomGraph.Part (Fin r)) where
  groups : AtomGraph.Part (Fin r)
  five : groups.card = 5
  total : ∑ g ∈ groups, g.card = 13
  size : ∀ g ∈ groups, 2 ≤ g.card
  shorten : ∀ T ∈ Y, T \ S ∈ groups
  extend : ∀ g ∈ groups, g.card = 2 → ∃ T ∈ Y, T \ S = g

/-- Require the stationary information at every atom in both orders. -/
def Projected (D : SquareAlgorithm K r) : Prop :=
  ∀ a b : Fin 3, a ≠ b → ∀ S ∈ parts D a, Nonempty (Stationary S (parts D b))

section Counts
variable {D : SquareAlgorithm K r} {a b : Fin 3} {S : Support r}

lemma pairs_le_neighbors (G : Stationary S (parts D b)) :
    (G.groups.filter fun g => g.card = 2).card ≤ (neighbors S (parts D b)).card := by
  have sub : (G.groups.filter fun g => g.card = 2) ⊆
      (neighbors S (parts D b)).image (fun T => T \ S) := by
    intro g hg
    obtain ⟨hg',htwo⟩ := mem_filter.mp hg
    obtain ⟨T,ht,he⟩ := G.extend g hg' htwo
    refine mem_image.mpr ⟨T,mem_neighbors.mpr ⟨ht,?_⟩,he⟩
    have hh := card_sdiff_add_card_inter T S
    rw [he, htwo, parts_triple D b T ht] at hh
    rw [inter_comm]
    exact card_pos.mp (by omega)
  exact (card_le_card sub).trans card_image_le

theorem degree (hp : Projected D) (a b : Fin 3) (hab : a ≠ b) (S : Support r)
    (hs : S ∈ parts D a) : 2 ≤ (neighbors S (parts D b)).card := by
  obtain ⟨G⟩ := hp a b hab S hs
  have hb : (∑ _ ∈ G.groups, 3) ≤
      ∑ g ∈ G.groups, (g.card + if g.card = 2 then 1 else 0) := by
    refine sum_le_sum fun g hg => ?_
    have hg' := G.size g hg
    split <;> omega
  rw [sum_add_distrib, G.total, ← card_filter, sum_const, G.five] at hb
  apply le_trans _ (pairs_le_neighbors G)
  simp only [smul_eq_mul] at hb
  omega

theorem live (hp : Projected D) (he : ∃ b, (parts D b).Nonempty) (a : Fin 3) :
    (parts D a).Nonempty := by
  obtain ⟨b,S,hs⟩ := he
  by_cases h : b = a
  · subst b
    exact ⟨S,hs⟩
  · have hb := (degree hp b a h S hs).trans (card_le_card (neighbors_sub S _))
    exact card_pos.mp (by omega)

lemma short_inj (hab : a ≠ b) (hs : S ∈ parts D a) :
    Set.InjOn (fun T => T \ S) (parts D b : Set (Support r)) := by
  intro T ht R hr htr
  change T \ S = R \ S at htr
  have hu := card_sdiff_add_card_inter T S
  have hthin := parts_thin D b a hab.symm T ht S hs
  rw [parts_triple D b T ht] at hu
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T \ S).card by omega)
  apply parts_separate D b T ht R hr
  exact ⟨i, mem_inter.mpr ⟨(mem_sdiff.mp hi).1, (mem_sdiff.mp (htr ▸ hi)).1⟩⟩

lemma shorten_subset (G : Stationary S (parts D b)) :
    (parts D b).image (fun T => T \ S) ⊆ G.groups := by
  intro g hg
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hg
  exact G.shorten T ht

lemma at_most_five (hp : Projected D) (hab : a ≠ b) (hs : S ∈ parts D a) :
    (parts D b).card ≤ 5 := by
  obtain ⟨G⟩ := hp a b hab S hs
  have h := card_le_card (shorten_subset G)
  rwa [card_image_of_injOn (short_inj hab hs), G.five] at h

/-- All labels occurring in at least one atom of this part. -/
noncomputable def labels (D : SquareAlgorithm K r) (a : Fin 3) := (parts D a).biUnion id

lemma disjoint_parts (D : SquareAlgorithm K r) (a : Fin 3) :
    (parts D a : Set (Support r)).PairwiseDisjoint id := by
  intro X hx Y hy hxy
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hxy (parts_separate D a X hx Y hy ⟨i, mem_inter.mpr ⟨hi,hj⟩⟩)

lemma label_count (D : SquareAlgorithm K r) (a : Fin 3) :
    (labels D a).card = (parts D a).card * 3 := by
  unfold labels
  rw [card_biUnion (disjoint_parts D a)]
  calc
    _ = ∑ _ ∈ parts D a, 3 := sum_congr rfl fun x hx => parts_triple D a x hx
    _ = _ := by simp

lemma overlap_count (D : SquareAlgorithm K r) (b : Fin 3) (S : Support r) :
    (S ∩ labels D b).card = ∑ T ∈ parts D b, (S ∩ T).card := by
  unfold labels
  rw [inter_biUnion, card_biUnion]
  · rfl
  · intro X hx Y hy hxy
    exact Disjoint.mono inter_subset_right inter_subset_right (disjoint_parts D b hx hy hxy)

lemma label_overlap (D : SquareAlgorithm K r) (a b : Fin 3) :
    (labels D a ∩ labels D b).card =
      ∑ S ∈ parts D a, (S ∩ labels D b).card := by
  unfold labels
  rw [biUnion_inter, card_biUnion]
  · rfl
  · intro X hx Y hy hxy
    exact Disjoint.mono inter_subset_left inter_subset_left (disjoint_parts D a hx hy hxy)

/-- Five target vertices use every projected group. A source then meets
exactly two target labels because 15 minus 13 is two. -/
lemma overlap_two (hp : Projected D) (hab : a ≠ b) (hs : S ∈ parts D a)
    (hy : (parts D b).card = 5) : (S ∩ labels D b).card = 2 := by
  obtain ⟨G⟩ := hp a b hab S hs
  have hinj := short_inj hab hs
  have he := eq_of_subset_of_card_le (shorten_subset G)
    (show G.groups.card ≤ ((parts D b).image (fun T => T \ S)).card by
      rw [card_image_of_injOn hinj, hy, G.five])
  have hc := G.total
  rw [← he, sum_image hinj] at hc
  have hm : ∀ T ∈ parts D b, (T \ S).card + (S ∩ T).card = 3 := by
    intro T ht
    rw [inter_comm, card_sdiff_add_card_inter, parts_triple D b T ht]
  have hu : (∑ T ∈ parts D b, ((T \ S).card + (S ∩ T).card)) = ∑ _ ∈ parts D b, 3 :=
    sum_congr rfl hm
  rw [sum_add_distrib, hc, ← overlap_count, sum_const, hy] at hu
  simp only [smul_eq_mul] at hu
  omega

lemma overlap_lower (hp : Projected D) (hab : a ≠ b) (hs : S ∈ parts D a) :
    2 ≤ (S ∩ labels D b).card := by
  refine (degree hp a b hab S hs).trans ?_
  rw [overlap_count, neighbors, card_filter]
  refine sum_le_sum fun T _ => ?_
  split
  · rename_i h
    exact card_pos.mpr h
  · exact Nat.zero_le _

lemma large_union (hp : Projected D) (hab : a ≠ b) (hy : (parts D b).card = 5) :
    20 ≤ (labels D a ∪ labels D b).card := by
  have hx : (labels D a ∩ labels D b).card = (parts D a).card * 2 := by
    rw [label_overlap]
    simpa using sum_congr (s₁ := parts D a) (s₂ := parts D a)
      (f := fun S => (S ∩ labels D b).card) (g := fun _ => 2) rfl
      (fun S hs => overlap_two hp hab hs hy)
  have hz : (∑ _ ∈ parts D b, 2) ≤ (labels D a ∩ labels D b).card := by
    rw [inter_comm, label_overlap]
    exact sum_le_sum fun T ht => overlap_lower hp hab.symm ht
  rw [sum_const, hy, smul_eq_mul] at hz
  have hh := card_union_add_card_inter (labels D a) (labels D b)
  rw [label_count, label_count, hy] at hh
  omega

/-- On the union of consecutive parts the shared factors have rank at most one. -/
lemma rank_on_union (a : Fin 3) {i : Fin r}
    (hi : i ∈ labels D a ∪ labels D (a+1)) :
    (U (atPart D a) i).rank ≤ 1 := by
  rcases mem_union.mp hi with h | h
  · obtain ⟨X,hx,hix⟩ := mem_biUnion.mp h
    obtain ⟨B,_,⟨E⟩⟩ := parts_data D hx
    rw [E.first ⟨i,hix⟩]
    exact Matrix.rank_vecMulVec_le _ _
  · obtain ⟨X,hx,hix⟩ := mem_biUnion.mp h
    have hh := parts_data D hx
    rw [atPart_next] at hh
    obtain ⟨C,hc,⟨F⟩⟩ := hh
    have hm := F.last ⟨i,hix⟩
    rw [cycle_W] at hm
    have hn := mem_nonZeroDivisors_of_ne_zero ((hc i).mp hix)
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors _ hn, hm]
    exact Matrix.rank_vecMulVec_le _ _

private theorem weight_budget (Z : Finset (Fin r)) (f : Fin r → ℕ)
    (hu : ∀ i ∈ Z, f i ≤ 1) (hv : ∀ i, f i ≤ 3) (ht : 27 ≤ ∑ i, f i) :
    2 * Z.card + 27 ≤ 3 * r := by
  have h₁ : ∑ i ∈ Z, f i ≤ ∑ _ ∈ Z, 1 := sum_le_sum hu
  have h₂ : ∑ i ∈ Zᶜ, f i ≤ ∑ _ ∈ Zᶜ, 3 := sum_le_sum fun i _ => hv i
  rw [← sum_add_sum_compl Z] at ht
  simp only [sum_const, smul_eq_mul, mul_one, card_compl, Fintype.card_fin] at h₁ h₂
  have hz : Z.card ≤ r := by simpa using card_le_univ Z
  omega

/-- The rank sum obstruction bounds the number of labels on consecutive parts. -/
theorem rank_budget (D : SquareAlgorithm K r) (a : Fin 3) :
    2 * (labels D a ∪ labels D (a+1)).card + 27 ≤ 3 * r := by
  exact weight_budget (labels D a ∪ labels D (a+1)) (fun i => (U (atPart D a) i).rank)
    (fun i hi => rank_on_union (D := D) a (i := i) hi)
    (fun i => Matrix.rank_le_width (U (atPart D a) i)) (rank_sum_27 (atPart D a))

end Counts

section Rules
variable {D : SquareAlgorithm K 21}

/-- A fifth target would force at least 20 labels on two consecutive parts,
contradicting the rank sum budget of 18. -/
theorem small (hp : Projected D) (he : ∃ b, (parts D b).Nonempty) (b : Fin 3) :
    (parts D b).card ≤ 4 := by
  let a := b + 1 + 1
  have hab : a ≠ b := by dsimp [a]; omega
  have hn : b = a+1 := by dsimp [a]; omega
  obtain ⟨S,hs⟩ := live hp he a
  have hu := at_most_five hp hab hs
  by_contra! hl
  have hc := large_union hp hab (by omega)
  rw [hn] at hc
  have hr := rank_budget D a
  omega

/-- With the projection facts in hand, only the size-four estimate is needed
to supply the combinatorial rules. -/
theorem rules (hp : Projected D) (he : ∃ b, (parts D b).Nonempty)
    (few : ∀ a b, a ≠ b → (parts D b).card = 4 →
      ((parts D a).filter fun x => (neighbors x (parts D b)).card = 2).card ≤ 2) :
    AtomGraph.Rules (parts D) where
  live := live hp he
  small := small hp he
  triple := parts_triple D
  separate := parts_separate D
  thin := parts_thin D
  triangle := parts_triangle D
  degree := degree hp
  few := few

end Rules
end MatrixAlgebras.R017773.Small

