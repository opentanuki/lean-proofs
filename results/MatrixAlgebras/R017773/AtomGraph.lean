import OpenTanuki.Tensor.Basic

/-!
Combinatorial part of the incidence argument at atoms.

The vertices are the supports themselves. Thus two vertices meet if they
share a label. The incidence estimate for parts of size four is an explicit
input. No assumptions on a field or the number of labels are needed.
-/

namespace MatrixAlgebras.R017773.AtomGraph

open Finset

abbrev Part (ι : Type*) := Finset (Finset ι)

variable {ι κ : Type*} [DecidableEq ι]

def neighbors (x : Finset ι) (B : Part ι) : Part ι :=
  B.filter fun y => (x ∩ y).Nonempty

def high (A B : Part ι) : Part ι :=
  A.filter fun x => 3 ≤ (neighbors x B).card

@[simp] theorem mem_neighbors {x y : Finset ι} {B : Part ι} :
    y ∈ neighbors x B ↔ y ∈ B ∧ (x ∩ y).Nonempty := mem_filter

@[simp] theorem mem_high {x : Finset ι} {A B : Part ι} :
    x ∈ high A B ↔ x ∈ A ∧ 3 ≤ (neighbors x B).card := mem_filter

theorem neighbors_sub (x : Finset ι) (B : Part ι) : neighbors x B ⊆ B := filter_subset _ _
theorem high_sub (A B : Part ι) : high A B ⊆ A := filter_subset _ _

/-- Hypotheses supplied by the projection and the four-vertex argument.
The final count bounds the number of sources of degree two. -/
structure Rules (p : κ → Part ι) : Prop where
  live : ∀ a, (p a).Nonempty
  small : ∀ a, (p a).card ≤ 4
  triple : ∀ a, ∀ x ∈ p a, x.card = 3
  separate : ∀ a, ∀ x ∈ p a, ∀ y ∈ p a, (x ∩ y).Nonempty → x = y
  thin : ∀ a b, a ≠ b → ∀ x ∈ p a, ∀ y ∈ p b, (x ∩ y).card ≤ 1
  triangle : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ∀ x ∈ p a, ∀ y ∈ p b, ∀ z ∈ p c,
      (x ∩ y).Nonempty → (x ∩ z).Nonempty → (y ∩ z).Nonempty → (x ∩ y ∩ z).Nonempty
  degree : ∀ a b, a ≠ b → ∀ x ∈ p a, 2 ≤ (neighbors x (p b)).card
  few : ∀ a b, a ≠ b → (p b).card = 4 →
    ((p a).filter fun x => (neighbors x (p b)).card = 2).card ≤ 2

private theorem overlap {α : Type*} [DecidableEq α] {s t u : Finset α}
    (hs : s ⊆ u) (ht : t ⊆ u) :
    s.card + t.card ≤ u.card + (s ∩ t).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset hs ht)) _

namespace Rules
variable {p : κ → Part ι} (h : Rules p)
include h

/-- Two adjacent vertices have at most one common neighbor in the third part. -/
theorem common_le {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x y : Finset ι} (hx : x ∈ p a) (hy : y ∈ p b) (xy : (x ∩ y).Nonempty) :
    (neighbors x (p c) ∩ neighbors y (p c)).card ≤ 1 := by
  have lift (z) (hz : z ∈ neighbors x (p c) ∩ neighbors y (p c)) :
      z ∈ p c ∧ (x ∩ y ∩ z).Nonempty := by
    obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
    obtain ⟨hz', xz⟩ := mem_neighbors.mp hzx
    exact ⟨hz', h.triangle a b c ab ac bc x hx y hy z hz' xy xz
      (mem_neighbors.mp hzy).2⟩
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz', i, hi⟩ := lift z hz
  obtain ⟨hw', j, hj⟩ := lift w hw
  have eq := card_le_one.mp (h.thin a b ab x hx y hy)
    i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
  subst j
  exact h.separate c z hz' w hw' ⟨i, mem_inter.mpr ⟨(mem_inter.mp hi).2, (mem_inter.mp hj).2⟩⟩

/-- Across any edge, the two degrees toward the third part sum to at
most that part's size plus one. -/
theorem degree_sum_le {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x y : Finset ι} (hx : x ∈ p a) (hy : y ∈ p b) (xy : (x ∩ y).Nonempty) :
    (neighbors x (p c)).card + (neighbors y (p c)).card ≤ (p c).card + 1 :=
  (overlap (neighbors_sub x _) (neighbors_sub y _)).trans
    (Nat.add_le_add_left (h.common_le ab ac bc hx hy xy) _)

theorem three_le {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ (p c).card := by
  obtain ⟨x, hx⟩ := h.live a
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (h.degree a b ab x hx))
  obtain ⟨hy', xy⟩ := mem_neighbors.mp hy
  have hsum := h.degree_sum_le ab ac bc hx hy' xy
  have dx := h.degree a c ac x hx
  have dy := h.degree b c bc y hy'
  omega

/-- With three targets, each edge has a unique common target. -/
theorem common_eq_one {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hc : (p c).card = 3) {x y : Finset ι}
    (hx : x ∈ p a) (hy : y ∈ p b) (xy : (x ∩ y).Nonempty) :
    (neighbors x (p c) ∩ neighbors y (p c)).card = 1 := by
  apply Nat.le_antisymm (h.common_le ab ac bc hx hy xy)
  have hov := overlap (neighbors_sub x (p c)) (neighbors_sub y (p c))
  have dx := h.degree a c ac x hx
  have dy := h.degree b c bc y hy
  omega

/-- Every edge from x to B uses a different neighbor in C, so if C
has size three then x has exactly two neighbors in B as well. -/
theorem degree_of_three {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hc : (p c).card = 3) {x : Finset ι} (hx : x ∈ p a) :
    (neighbors x (p b)).card = 2 := by
  classical
  have ex (y : ↥(neighbors x (p b))) :
      ∃ z : ↥(neighbors x (p c)), (y.val ∩ z.val).Nonempty := by
    obtain ⟨hy, xy⟩ := mem_neighbors.mp y.property
    obtain ⟨z, hz⟩ := card_pos.mp (by
      rw [h.common_eq_one ab ac bc hc hx hy xy]
      decide : 0 < (neighbors x (p c) ∩ neighbors y.val (p c)).card)
    exact ⟨⟨z, (mem_inter.mp hz).1⟩, (mem_neighbors.mp (mem_inter.mp hz).2).2⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro y y' he
    obtain ⟨hz, xz⟩ := mem_neighbors.mp (f y).property
    have yz := hf y'
    rw [← he] at yz
    apply Subtype.ext
    apply card_le_one.mp (h.common_le ac ab bc.symm hx hz xz) y.val _ y'.val
    · exact mem_inter.mpr ⟨y'.property, mem_neighbors.mpr
        ⟨(mem_neighbors.mp y'.property).1, by rw [inter_comm]; exact yz⟩⟩
    · exact mem_inter.mpr ⟨y.property, mem_neighbors.mpr
        ⟨(mem_neighbors.mp y.property).1, by rw [inter_comm]; exact hf y⟩⟩
  have hle := card_le_card_of_injective inj
  have dx := h.degree a b ab x hx
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) dx)
  obtain ⟨hy', xy⟩ := mem_neighbors.mp hy
  have hsum := h.degree_sum_le ab ac bc hx hy' xy
  have dy := h.degree b c bc y hy'
  omega

/-- A part of size four forces every other part to have size four. -/
theorem four_transfer {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hb : (p b).card = 4) :
    (p c).card = 4 := by
  by_contra hn
  have hc := h.three_le ab ac bc
  have uc := h.small c
  have eq : (p c).card = 3 := by omega
  have count := h.few a b ab hb
  have sub : p a ⊆ (p a).filter (fun x => (neighbors x (p b)).card = 2) := by
    intro x hx
    exact mem_filter.mpr ⟨hx, h.degree_of_three ab ac bc eq hx⟩
  have lo := h.three_le bc ab.symm ac.symm
  have hi := (card_le_card sub).trans count
  omega


/-- Between parts of size four, at least two sources have degree at least three. -/
theorem two_high {a b : κ} (ab : a ≠ b) (ha : (p a).card = 4) (hb : (p b).card = 4) :
    2 ≤ (high (p a) (p b)).card := by
  have le : p a \ high (p a) (p b) ⊆ (p a).filter (fun x => (neighbors x (p b)).card = 2) := by
    intro x hx
    obtain ⟨xa, xn⟩ := mem_sdiff.mp hx
    have lo := h.degree a b ab x xa
    have hi : ¬ 3 ≤ (neighbors x (p b)).card := fun hc => xn (mem_high.mpr ⟨xa, hc⟩)
    exact mem_filter.mpr ⟨xa, by omega⟩
  have bound := (card_le_card le).trans (h.few a b ab hb)
  rw [card_sdiff_of_subset (high_sub _ _)] at bound
  omega

/-- A vertex of high degree toward C cannot meet another such vertex. -/
theorem avoid_high {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x : Finset ι} (hx : x ∈ high (p a) (p c)) :
    neighbors x (p b) ⊆ p b \ high (p b) (p c) := by
  intro y hy
  obtain ⟨yb, xy⟩ := mem_neighbors.mp hy
  refine mem_sdiff.mpr ⟨yb, ?_⟩
  intro yh
  obtain ⟨xa, dx⟩ := mem_high.mp hx
  have dy := (mem_high.mp yh).2
  have le := h.degree_sum_le ab ac bc xa yb xy
  have upper := h.small c
  omega

/-- In the all-four case a vertex of A with high degree toward C meets
every vertex of B with high degree toward A. -/
theorem cross_edge {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : (p a).card = 4) (hb : (p b).card = 4) (hc : (p c).card = 4)
    {x y : Finset ι} (hx : x ∈ high (p a) (p c)) (hy : y ∈ high (p b) (p a)) :
    (x ∩ y).Nonempty := by
  have cover : neighbors x (p b) = p b \ high (p b) (p c) := by
    apply eq_of_subset_of_card_le (h.avoid_high ab ac bc hx)
    rw [card_sdiff_of_subset (high_sub _ _)]
    have lo := h.degree a b ab x (mem_high.mp hx).1
    have hi := h.two_high bc hb hc
    omega
  have avoid := card_le_card (h.avoid_high bc ab.symm ac.symm hy)
  rw [card_sdiff_of_subset (high_sub _ _)] at avoid
  have hi := h.two_high ac.symm hc ha
  have miss : y ∉ high (p b) (p c) := by
    intro hmem
    have h3 := (mem_high.mp hmem).2
    omega
  have hit : y ∈ neighbors x (p b) := by
    rw [cover]
    exact mem_sdiff.mpr ⟨(mem_high.mp hy).1, miss⟩
  exact (mem_neighbors.mp hit).2

theorem not_all_four {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : (p a).card = 4) (hb : (p b).card = 4) (hc : (p c).card = 4) : False := by
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.two_high ab ha hb))
  obtain ⟨xa, dx⟩ := mem_high.mp hx
  have ov := overlap (neighbors_sub x (p b)) (high_sub (p b) (p c))
  have db := h.two_high bc hb hc
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (neighbors x (p b) ∩ high (p b) (p c)).card by omega)
  obtain ⟨hxy, yh⟩ := mem_inter.mp hy
  obtain ⟨yb, xy⟩ := mem_neighbors.mp hxy
  have sub : high (p c) (p a) ⊆ neighbors x (p c) ∩ neighbors y (p c) := by
    intro z hz
    have zc := (mem_high.mp hz).1
    have xz := h.cross_edge ac ab bc.symm ha hc hb hx hz
    have zy := h.cross_edge bc.symm ac.symm ab.symm hc hb ha hz yh
    exact mem_inter.mpr ⟨mem_neighbors.mpr ⟨zc, xz⟩, mem_neighbors.mpr
      ⟨zc, by rw [inter_comm]; exact zy⟩⟩
  have lo := h.two_high ac.symm hc ha
  have hi := (card_le_card sub).trans (h.common_le ab ac bc xa yb xy)
  omega

/-- Every part has exactly three vertices. -/
theorem part_size {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (p c).card = 3 := by
  have lo := h.three_le ab ac bc
  have hi := h.small c
  by_contra ne
  have hc : (p c).card = 4 := by omega
  have ha := h.four_transfer bc ab.symm ac.symm hc
  have hb := h.four_transfer ac ab bc.symm hc
  exact h.not_all_four ab ac bc ha hb hc

/-- Every vertex has exactly two neighbors in either other part. -/
theorem degree_two {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x : Finset ι} (hx : x ∈ p a) : (neighbors x (p b)).card = 2 :=
  h.degree_of_three ab ac bc (h.part_size ab ac bc) hx


/-- The nonedges from any one vertex pick out a unique opposite vertex. -/
theorem missing_one {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x : Finset ι} (hx : x ∈ p a) :
    ∃! y, y ∈ p b ∧ ¬(x ∩ y).Nonempty := by
  have hcard : (p b \ neighbors x (p b)).card = 1 := by
    rw [card_sdiff_of_subset (neighbors_sub _ _), h.part_size ac ab bc.symm,
      h.degree_two ab ac bc hx]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have eq (t) : t ∈ p b ∧ ¬(x ∩ t).Nonempty ↔ t = y := by
    rw [← mem_singleton, ← hy]
    simp only [mem_sdiff, mem_neighbors]
    exact ⟨fun h => ⟨h.1, fun u => h.2 u.2⟩, fun h => ⟨h.1, fun u => h.2 ⟨h.1, u⟩⟩⟩
  exact ⟨y, (eq y).mpr rfl, fun t ht => (eq t).mp ht⟩

/-- The three nonedge matchings are consistent. -/
theorem aligned {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x y z : Finset ι} (hx : x ∈ p a) (hy : y ∈ p b) (hz : z ∈ p c)
    (xy : ¬(x ∩ y).Nonempty) (xz : ¬(x ∩ z).Nonempty) : ¬(y ∩ z).Nonempty := by
  intro yz
  have miss (w : Finset ι) (xw : ¬(x ∩ w).Nonempty) :
      neighbors w (p a) ⊆ (p a).erase x := by
    intro t ht
    obtain ⟨ta, wt⟩ := mem_neighbors.mp ht
    refine mem_erase.mpr ⟨?_, ta⟩
    intro e
    subst t
    exact xw (by rw [inter_comm]; exact wt)
  have ov := overlap (miss y xy) (miss z xz)
  rw [card_erase_of_mem hx, h.part_size bc ab.symm ac.symm] at ov
  have dy := h.degree b a ab.symm y hy
  have dz := h.degree c a ac.symm z hz
  have hi := h.common_le bc ab.symm ac.symm hy hz yz
  omega

/-- Each label on an edge belongs to a triangle. -/
theorem complete_edge {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x y : Finset ι} (hx : x ∈ p a) (hy : y ∈ p b) {i : ι} (ix : i ∈ x) (iy : i ∈ y) :
    ∃ z ∈ p c, i ∈ z := by
  have ixy := mem_inter.mpr ⟨ix, iy⟩
  have xy : (x ∩ y).Nonempty := ⟨i, ixy⟩
  have eq := h.common_eq_one ab ac bc (h.part_size ab ac bc) hx hy xy
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.lt_of_lt_of_eq (by decide : 0 < 1) eq.symm)
  obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
  obtain ⟨hz', xz⟩ := mem_neighbors.mp hzx
  obtain ⟨j, hj⟩ := h.triangle a b c ab ac bc x hx y hy z hz' xy xz (mem_neighbors.mp hzy).2
  have ij := card_le_one.mp (h.thin a b ab x hx y hy) i ixy j (mem_inter.mp hj).1
  subst j
  exact ⟨z, hz', (mem_inter.mp hj).2⟩


/-- Each support has a unique single label, outside both other parts.
Its other two labels are triangle labels by complete_edge. -/
theorem single_label {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x : Finset ι} (hx : x ∈ p a) :
    ∃! i, i ∈ x ∧ (∀ y ∈ p b, i ∉ y) ∧ (∀ z ∈ p c, i ∉ z) := by
  obtain ⟨y, y', diff, pair⟩ := card_eq_two.mp (h.degree_two ab ac bc hx)
  have hy : y ∈ neighbors x (p b) := by simp [pair]
  have hy' : y' ∈ neighbors x (p b) := by simp [pair]
  obtain ⟨yb, i, hi⟩ := mem_neighbors.mp hy
  obtain ⟨y'b, j, hj⟩ := mem_neighbors.mp hy'
  obtain ⟨ix, iy⟩ := mem_inter.mp hi
  obtain ⟨jx, jy⟩ := mem_inter.mp hj
  have ij : i ≠ j := by
    intro he
    subst j
    exact diff (h.separate b y yb y' y'b ⟨i, mem_inter.mpr ⟨iy, jy⟩⟩)
  have sub : ({i, j} : Finset ι) ⊆ x := insert_subset ix (singleton_subset_iff.mpr jx)
  have hc : (x \ {i, j}).card = 1 := by
    rw [card_sdiff_of_subset sub, card_pair ij, h.triple a x hx]
  obtain ⟨k, hk⟩ := card_eq_one.mp hc
  have mem : k ∈ x \ ({i, j} : Finset ι) := by simp [hk]
  obtain ⟨kx, kk⟩ := mem_sdiff.mp mem
  have exb (t) (ht : t ∈ p b) : k ∉ t := by
    intro kt
    have tn : t ∈ neighbors x (p b) := mem_neighbors.mpr ⟨ht, ⟨k, mem_inter.mpr ⟨kx, kt⟩⟩⟩
    rw [pair, mem_insert, mem_singleton] at tn
    rcases tn with rfl | rfl
    · have ki := card_le_one.mp (h.thin a b ab x hx t ht) k (mem_inter.mpr ⟨kx, kt⟩) i hi
      exact kk (mem_insert.mpr (.inl ki))
    · have kj := card_le_one.mp (h.thin a b ab x hx t ht) k (mem_inter.mpr ⟨kx, kt⟩) j hj
      exact kk (mem_insert.mpr (.inr (mem_singleton.mpr kj)))
  have exc (t) (ht : t ∈ p c) : k ∉ t := by
    intro kt
    obtain ⟨w, hw, kw⟩ := h.complete_edge ac ab bc.symm hx ht kx kt
    exact exb w hw kw
  refine ⟨k, ⟨kx, exb, exc⟩, ?_⟩
  rintro u ⟨ux, ub, -⟩
  rw [← mem_singleton, ← hk]
  refine mem_sdiff.mpr ⟨ux, ?_⟩
  intro hu
  rw [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ub y yb iy
  · exact ub y' y'b jy

end Rules
end MatrixAlgebras.R017773.AtomGraph
