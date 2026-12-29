import MatrixAlgebras.R017773.Small
import MatrixAlgebras.R017773.Placement

/-! From stationary groups to the two additional triples in the final configuration. -/

namespace MatrixAlgebras.R017773.Extras

open Finset OpenTanuki Matrix MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Placement
open MatrixAlgebras.R017773.AtomGraph

variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {X G : Support r} {B : Mat K}

/-- Explicit upstream group data. In addition to the cardinality conditions,
stationary groups are disjoint, and each triple carries one shortened
rank-one test with a one-dimensional family of projected rows. -/
structure Geometry (E : AtomData d B X) (P : Stationary X (parts d 2)) : Prop where
  disjoint : (P.groups : Set (Support r)).PairwiseDisjoint id
  triple : ∀ g ∈ P.groups, g.card = 3 → ∃ a s w,
    Slice (d := d) X g a s ∧ ∀ i ∈ g, E.y ᵥ* V d i ∈ K ∙ w

/-- Geometric input for the ordered pair B, C in the three-vertex configuration. -/
def Data (d : SquareAlgorithm K r) : Prop :=
  ∀ {X B} (E : AtomData d B X), IsSupport d B X → X ∈ parts d 1 →
    (parts d 2).card = 3 → (neighbors X (parts d 2)).card = 2 →
    ∃ P : Stationary X (parts d 2), Geometry E P

section Count
variable {a b : Fin 3} (P : Stationary X (parts d b))

/-- The shortened supports of the actual atoms. -/
noncomputable def used (X : Support r) (Y : AtomGraph.Part (Fin r)) :=
  Y.image (fun T => T \ X)

lemma used_size (hab : a ≠ b) (hx : X ∈ parts d a) :
    (used X (parts d b)).card = (parts d b).card :=
  card_image_of_injOn (short_inj hab hx)

lemma unused_size (hab : a ≠ b) (hx : X ∈ parts d a) :
    (P.groups \ used X (parts d b)).card = 5 - (parts d b).card := by
  have h : used X (parts d b) ⊆ P.groups := shorten_subset P
  rw [card_sdiff_of_subset h, P.five, used_size hab hx]

lemma unused_ge {g : Support r} (hg : g ∈ P.groups \ used X (parts d b)) : 3 ≤ g.card := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hg
  have hl := P.size g h₁
  by_contra! h
  obtain ⟨T,ht,he⟩ := P.extend g h₁ (by omega)
  exact h₂ (mem_image.mpr ⟨T,ht,he⟩)

lemma used_total (hab : a ≠ b) (hx : X ∈ parts d a) :
    (∑ g ∈ used X (parts d b), g.card) + (neighbors X (parts d b)).card =
      (parts d b).card * 3 := by
  unfold used neighbors
  rw [sum_image (short_inj hab hx), card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ parts d b, 3 := by
      refine sum_congr rfl fun T ht => ?_
      have h := card_sdiff_add_card_inter T X
      rw [inter_comm, parts_triple d b T ht] at h
      have hl := parts_thin d a b hab X hx T ht
      split
      · rename_i he
        have := card_pos.mpr he
        omega
      · rename_i he
        rw [not_nonempty_iff_eq_empty] at he
        rw [he, card_empty] at h
        omega
    _ = _ := by simp

lemma unused_three (hab : a ≠ b) (hx : X ∈ parts d a)
    (hy : (parts d b).card ≤ 5) (deg : (neighbors X (parts d b)).card = 2)
    {g : Support r} (hg : g ∈ P.groups \ used X (parts d b)) : g.card = 3 := by
  let Z := P.groups \ used X (parts d b)
  have hw := used_total hab hx
  have hz : Z.card = 5 - (parts d b).card := unused_size P hab hx
  have ht : ∑ i ∈ Z, i.card = Z.card * 3 := by
    have hsum : (∑ i ∈ Z, i.card) + ∑ i ∈ used X (parts d b), i.card = 13 :=
      (sum_sdiff (shorten_subset P)).trans P.total
    rw [deg] at hw
    omega
  have hh : (∑ _ ∈ Z.erase g, 3) ≤ ∑ i ∈ Z.erase g, i.card :=
    sum_le_sum fun i hi => unused_ge P (mem_of_mem_erase hi)
  rw [sum_const, smul_eq_mul, card_erase_of_mem (show g ∈ Z from hg)] at hh
  have he := sum_erase_add (s := Z) (fun i => i.card) (show g ∈ Z from hg)
  have hg₀ := unused_ge P hg
  omega

end Count

section Direction
variable (E : AtomData d B X) {a s : Vec 3 K}

lemma vector_in_line {a v : Vec 3 K} (ha : a ≠ 0)
    (hv : ∀ u : Vec 3 K, u ⬝ᵥ a = 0 → u ⬝ᵥ v = 0) : v ∈ K ∙ a := by
  obtain ⟨i,hi⟩ := nonzero_coord ha
  refine Submodule.mem_span_singleton.mpr ⟨v i / a i, ?_⟩
  funext j
  have hh := hv (Pi.single j (a i) - Pi.single i (a j)) (by
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self])
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, sub_eq_zero] at hh
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
  exact (mul_comm _ _).trans (hh.symm.trans (mul_comm _ _))

lemma reverse_line {x y : Vec 3 K} (hx : x ≠ 0) (h : x ∈ K ∙ y) : y ∈ K ∙ x := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  have h0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact hx hc.symm
  exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ h0]⟩

/-- The projected image of every first matrix of a shortened test is on
the column line of its test matrix. -/
theorem slice_line (T : Slice (d := d) X G a s) (i : Fin r) (hi : i ∈ G)
    (z : Vec 3 K) (hz : E.y ⬝ᵥ z = 0) : U d i *ᵥ z ∈ K ∙ a := by
  have ha : a ≠ 0 := by
    intro h
    exact T.active i hi (by simp [gamma, h, vecMulVec_apply])
  apply vector_in_line ha
  intro u hu
  let t := fun j => wt d u z (vecMulVec a s) j • V d j
  have eq : (∑ j : G, wt d u z (vecMulVec a s) j.val • V d j.val) = 0 := by
    rw [sum_coe_sort G t]
    rw [sum_subset (subset_univ G) (fun j _ hj => ?_)]
    · exact (contraction d u z a s).trans (by rw [hu, zero_smul])
    dsimp [t, wt]
    by_cases h : gamma d j (vecMulVec a s) = 0
    · simp [h]
    · have hX := (T.support j h).resolve_left hj
      have he := E.first ⟨j,hX⟩
      simp only [he, vecMulVec_mulVec, hz, MulOpposite.op_zero, zero_smul, dotProduct_zero,
        zero_mul]
  have hw := Fintype.linearIndependent_iff.mp T.independent _ eq ⟨i,hi⟩
  exact (mul_eq_zero.mp hw).resolve_right (T.active i hi)

include E in
lemma slice_direction (T : Slice (d := d) X G a s) : OneDirection d G (row E.y) := by
  intro i hi x hx hn j hj z hz
  exact Submodule.mem_span_singleton_trans (slice_line E T j hj z hz)
    (reverse_line hn (slice_line E T i hi x hx))

end Direction

section Assembly

variable {E : AtomData d B X} {P : Stationary X (parts d 2)}

lemma active_row (hE : IsSupport d B X) {a s : Vec 3 K}
    (T : Slice (d := d) X G a s) (size : G.card = 3)
    (unused : G ∉ used X (parts d 2)) (L : AtomData d B X) :
    s ⬝ᵥ L.x ≠ 0 := by
  intro he
  have h0 (i : Fin r) (hi : i ∈ X) : gamma d i (vecMulVec a s) = 0 := by
    have hz := scaled_gamma d (L.last ⟨i,hi⟩) a s
    rw [he, mul_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left ((hE i).mp hi)
  have hg : G ∈ parts d 2 := by
    refine (mem_parts d 2 G).mpr ⟨size, vecMulVec a s, ?_⟩
    intro i
    have eq : beta (atPart d 2) (vecMulVec a s) i = gamma d i (vecMulVec a s) := by
      simp [atPart, beta, gamma]
    rw [eq]
    exact ⟨T.active i, fun hh => (T.support i hh).resolve_right fun hi => hh (h0 i hi)⟩
  apply unused
  exact mem_image.mpr ⟨G,hg,sdiff_eq_self_of_disjoint T.disjoint⟩

lemma extra (hE : IsSupport d B X) (hx : X ∈ parts d 1)
    (hy : (parts d 2).card ≤ 5) (deg : (neighbors X (parts d 2)).card = 2)
    (geom : Geometry E P) (hg : G ∈ P.groups \ used X (parts d 2)) : Extra E G := by
  have hsz := unused_three P (by decide : (1 : Fin 3) ≠ 2) hx hy deg hg
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hg
  obtain ⟨a,s,w,T,hrow⟩ := geom.triple G hin hsz
  refine ⟨hsz,?_,slice_direction E T,a,s,w,T,active_row hE T hsz hout E,hrow⟩
  intro F hF
  have hne : F \ X ≠ G := fun h => hout (mem_image.mpr ⟨F,hF,h⟩)
  have hd : Disjoint (F \ X) G := geom.disjoint (P.shorten F hF) hin hne
  apply disjoint_left.mpr
  intro i hi hj
  exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hi,disjoint_left.mp T.disjoint hj⟩) hj

/-- The two extra triples in the three-vertex case follow from the group
profile and the geometry of each shortened test. -/
theorem extras (h : Data d) : Placement.Extras d := by
  intro X B E hs hx hy hd
  obtain ⟨P,hP⟩ := h E hs hx hy hd
  have hc := unused_size P (by decide : (1 : Fin 3) ≠ 2) hx
  rw [hy] at hc
  obtain ⟨g,k,hne,hpair⟩ := card_eq_two.mp hc
  have hg : g ∈ P.groups \ used X (parts d 2) := by simp [hpair]
  have hk : k ∈ P.groups \ used X (parts d 2) := by simp [hpair]
  have hdj : Disjoint g k := hP.disjoint (mem_sdiff.mp hg).1 (mem_sdiff.mp hk).1 hne
  have hb : (parts d 2).card ≤ 5 := by omega
  exact ⟨g,k,hdj, extra hs hx hb hd hP hg, extra hs hx hb hd hP hk⟩

end Assembly
end MatrixAlgebras.R017773.Extras

