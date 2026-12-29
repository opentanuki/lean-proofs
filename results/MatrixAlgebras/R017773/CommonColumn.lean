import MatrixAlgebras.R017773.Linearize
import MatrixAlgebras.R017773.External

/-!
An alternative end to the four-vertex trace argument. A common column of
the single labels forces too many A atoms into a plane. This step uses
the two-coordinate bound on plane-supported tests, without the bound
on the number of labels on a column line.
-/

namespace MatrixAlgebras.R017773.CommonColumn
open OpenTanuki Finset Matrix MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.AtomGraph
open MatrixAlgebras.R017773.Incidence

noncomputable section
variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {X R F : Support r} {a b c : Fin 3}

section Count

/-- Two adjacent supports have at most one common neighbor. The size-four
estimate is not needed for this fact. -/
lemma common (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hx : X ∈ parts d a) (hy : R ∈ parts d b) (xy : (X ∩ R).Nonempty) :
    (neighbors X (parts d c) ∩ neighbors R (parts d c)).card ≤ 1 := by
  have lift (Z) (hz : Z ∈ neighbors X (parts d c) ∩ neighbors R (parts d c)) :
      Z ∈ parts d c ∧ (X ∩ R ∩ Z).Nonempty := by
    obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
    obtain ⟨hz',xz⟩ := mem_neighbors.mp hzx
    exact ⟨hz',parts_triangle d _ _ _ ab ac bc X hx R hy Z hz' xy xz
      (mem_neighbors.mp hzy).2⟩
  apply card_le_one.mpr
  intro Z hz T ht
  obtain ⟨hz',i,hi⟩ := lift Z hz
  obtain ⟨ht',j,hj⟩ := lift T ht
  have eq := card_le_one.mp (parts_thin d a b ab X hx R hy)
    i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
  subst j
  exact parts_separate d c Z hz' T ht' ⟨i,mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩⟩

lemma meet_bound (d : SquareAlgorithm K r) (I : Support r) :
    (neighbors I (parts d 0)).card ≤ I.card := by
  have h : (neighbors I (parts d 0)).card ≤ (I ∩ labels d 0).card := by
    rw [neighbors, card_filter, overlap_count]
    apply sum_le_sum
    intro R _
    split
    · rename_i h
      exact card_pos.mpr h
    · exact Nat.zero_le _
  exact h.trans (card_le_card inter_subset_left)

/-- In a triple, an element outside a given pair is unique. -/
lemma out_unique {I J : Support r} {i j : Fin r} (hsize : I.card = 3)
    (h : 2 ≤ (I ∩ J).card) (hi : i ∈ I) (hj : j ∈ I)
    (ni : i ∉ J) (nj : j ∉ J) : i = j := by
  have hc := card_sdiff_add_card_inter I J
  exact card_le_one.mp (show (I \ J).card ≤ 1 by omega)
    _ (mem_sdiff.mpr ⟨hi,ni⟩) _ (mem_sdiff.mpr ⟨hj,nj⟩)

end Count

section Plane

/-- On an A atom, if one W kills z, all the W on it do. Therefore a
two-coordinate test bound detects every A atom of this kind. -/
theorem plane (cap : External.Two (flip d)) {z : Vec 3 K} (hz : z ≠ 0) :
    ∃ P ⊆ parts d 0, P.card ≤ 2 ∧
      ∀ R ∈ parts d 0, R ∉ P → ∀ i ∈ R, W d i *ᵥ z ≠ 0 := by
  obtain ⟨I,small,det⟩ := cap z hz
  refine ⟨neighbors I (parts d 0), neighbors_sub _ _, (meet_bound _ _).trans small,?_⟩
  intro R hr miss i hi he
  obtain ⟨A,ha,⟨L⟩⟩ := Frame.a_data hr
  have hkill (k : R) : W d k.val = vecMulVec (L.z k) L.y := by
    simpa only [cycle_U, cycle_V] using L.first k
  rw [hkill ⟨i,hi⟩, Frame.outer_mulVec] at he
  have hy := (smul_eq_zero.mp he).resolve_right (L.z_ne _)
  have eq (j : Fin r) : gamma (flip d) j Aᵀ = beta (cycle (cycle d)) A j := by
    rw [gamma,beta,cycle_V,cycle_W,sum_comm]
    rfl
  have hz' : Aᵀ = 0 := by
    apply det
    · intro j hj
      rw [eq]
      by_contra hn
      have hR := (ha _).mpr hn
      obtain ⟨w,hw⟩ := (External.mem_outside _).mp hj
      apply hw
      have hu : U (flip d) j = (W d j)ᵀ := rfl
      rw [External.b,hu,dotProduct_mulVec,vecMul_transpose,hkill ⟨j,hR⟩,
        Frame.outer_mulVec,hy,zero_smul,zero_dotProduct]
    · intro j hj
      rw [eq]
      by_contra hn
      exact miss (mem_neighbors.mpr ⟨hr,j,mem_inter.mpr ⟨hj,(ha _).mpr hn⟩⟩)
  exact (ha _).mp hi (by rw [← eq, hz']; simp [gamma])

end Plane

section Witness
variable {D : SquareAlgorithm K 21} {R T H F X : Support 21}
variable (hp : Projected D)

/-- An A atom not on the common plane does not touch any triangle
through a low-degree B atom. -/
def Avoid (D : SquareAlgorithm K 21) (R : Support 21) : Prop :=
  ∀ X ∈ two D, ∀ i ∈ R, i ∈ X → i ∉ labels D 2

def Witness (D : SquareAlgorithm K 21) (R : Support 21) (H F : Support 21) : Prop :=
  H ∈ parts D 1 \ two D ∧ F ∈ parts D 2 ∧ ¬(H ∩ F).Nonempty ∧
    ∃ j ∈ R ∩ F, j ∉ labels D 1

lemma only_high (hthree : 3 ≤ (two D).card) (hsize : (parts D 1).card ≤ 4) :
    (parts D 1 \ two D).card ≤ 1 := by
  rw [card_sdiff_of_subset (show two D ⊆ parts D 1 from filter_subset _ _)]
  omega

include hp

/-- An avoiding A atom meets the unique high-degree B atom in a
triangle and has a second C neighbor that misses this B atom. -/
theorem witness (hthree : 3 ≤ (two D).card) (hr : R ∈ parts D 0) (avoid : Avoid D R) :
    ∃ H F, Witness D R H F := by
  have hsize := parts_triple D 0 R hr
  have hB := overlap_lower hp (by decide : (0 : Fin 3) ≠ 1) hr
  have hC := overlap_lower hp (by decide : (0 : Fin 3) ≠ 2) hr
  obtain ⟨i,hi⟩ : ((R ∩ labels D 1) ∩ (R ∩ labels D 2)).Nonempty := by
    have hu := card_union_add_card_inter (R ∩ labels D 1) (R ∩ labels D 2)
    have hb := card_le_card (union_subset
      (inter_subset_left : R ∩ labels D 1 ⊆ R) (inter_subset_left : R ∩ labels D 2 ⊆ R))
    apply card_pos.mp
    omega
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  obtain ⟨hir,hiC⟩ := mem_inter.mp h₂
  obtain ⟨H,hh,hih⟩ := mem_biUnion.mp (mem_inter.mp h₁).2
  have high : H ∈ parts D 1 \ two D := mem_sdiff.mpr ⟨hh,fun h => avoid H h i hir hih hiC⟩
  obtain ⟨j,hj,hij⟩ := exists_mem_ne (show 1 < (R ∩ labels D 2).card from hC) i
  obtain ⟨hjr,hjC⟩ := mem_inter.mp hj
  obtain ⟨F,hf,hjf⟩ := mem_biUnion.mp hjC
  have miss : j ∉ labels D 1 := by
    intro hm
    obtain ⟨X,hx,hjx⟩ := mem_biUnion.mp hm
    have high' : X ∈ parts D 1 \ two D :=
      mem_sdiff.mpr ⟨hx,fun h => avoid X h j hjr hjx hjC⟩
    have eq := card_le_one.mp (only_high hthree (small hp ⟨0,R,hr⟩ 1)) X high' H high
    subst X
    exact hij (card_le_one.mp (parts_thin D 0 1 (by decide) R hr H hh) j
      (mem_inter.mpr ⟨hjr,hjx⟩) i (mem_inter.mpr ⟨hir,hih⟩))
  refine ⟨H,F,high,hf,?_,j,mem_inter.mpr ⟨hjr,hjf⟩,miss⟩
  intro h
  obtain ⟨k,hk⟩ := parts_triangle D 0 1 2 (by decide) (by decide) (by decide) R hr H hh F hf
    ⟨i,mem_inter.mpr ⟨hir,hih⟩⟩ ⟨j,mem_inter.mpr ⟨hjr,hjf⟩⟩ h
  obtain ⟨hkrh,hkf⟩ := mem_inter.mp hk
  obtain ⟨hkr,hkh⟩ := mem_inter.mp hkrh
  have eq := card_le_one.mp (parts_thin D 0 2 (by decide) R hr F hf)
    k (mem_inter.mpr ⟨hkr,hkf⟩) j (mem_inter.mpr ⟨hjr,hjf⟩)
  exact miss (mem_biUnion.mpr ⟨H,hh,eq ▸ hkh⟩)

theorem unique_avoid (hthree : 3 ≤ (two D).card) (hc : (parts D 2).card = 4)
    (hr : R ∈ parts D 0) (ar : Avoid D R) (ht : T ∈ parts D 0) (at' : Avoid D T) : R = T := by
  obtain ⟨H,F,hh,hf,miss,j,hj,hj'⟩ := witness hp hthree hr ar
  obtain ⟨H',F',hh',hf',miss',k,hk,hk'⟩ := witness hp hthree ht at'
  have eq := card_le_one.mp (only_high hthree (small hp ⟨0,R,hr⟩ 1)) H' hh' H hh
  subst H'
  obtain ⟨hh₀,hh₁⟩ := mem_sdiff.mp hh
  have hg : (neighbors H (parts D 2)).card ≠ 2 := fun e => hh₁ (mem_filter.mpr ⟨hh₀,e⟩)
  have hd := degree hp 1 2 (by decide) H hh₀
  have hone : (parts D 2 \ neighbors H (parts D 2)).card ≤ 1 := by
    rw [card_sdiff_of_subset (neighbors_sub _ _)]
    omega
  have eq' := card_le_one.mp hone F' (mem_sdiff.mpr ⟨hf',fun h => miss' (mem_neighbors.mp h).2⟩)
    F (mem_sdiff.mpr ⟨hf,fun h => miss (mem_neighbors.mp h).2⟩)
  subst F'
  obtain ⟨hjr,hjf⟩ := mem_inter.mp hj
  obtain ⟨hkt,hkf⟩ := mem_inter.mp hk
  have he := out_unique (parts_triple D 2 F hf) (overlap_lower hp (by decide : (2 : Fin 3) ≠ 1) hf)
    hjf hkf hj' hk'
  exact parts_separate D 0 R hr T ht ⟨k,mem_inter.mpr ⟨he ▸ hjr,hkt⟩⟩

/-- The avoiding witness has an untriangulated edge to F. Every B
neighbor of F would then have to meet both of the other A atoms. -/
theorem obstruct (hthree : 3 ≤ (two D).card) (hc : (parts D 2).card = 4)
    {P : AtomGraph.Part (Fin 21)} (hle : P.card ≤ 2)
    (ha : ∀ R ∈ parts D 0, R ∉ P → Avoid D R) : False := by
  obtain ⟨R,hr,nr⟩ : ∃ R ∈ parts D 0, R ∉ P := by
    by_contra! sub
    have size := (card_le_card (show parts D 0 ⊆ P from sub)).trans hle
    obtain ⟨F,hf⟩ := card_pos.mp (show 0 < (parts D 2).card by omega)
    have hd := degree hp 2 1 (by decide) F hf
    obtain ⟨X,hx⟩ := card_pos.mp (show 0 < (neighbors F (parts D 1)).card by omega)
    obtain ⟨hx',he⟩ := mem_neighbors.mp hx
    have hu := common (by decide : (2 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0)
      (by decide) hf hx' he
    have heq := eq_of_subset_of_card_le (neighbors_sub F (parts D 0))
      (size.trans (degree hp 2 0 (by decide) F hf))
    rw [heq,inter_eq_right.mpr (neighbors_sub _ _)] at hu
    have := degree hp 1 0 (by decide) X hx'
    omega
  have ar := ha R hr nr
  obtain ⟨H,F,_,hf,_,j,hj,hj'⟩ := witness hp hthree hr ar
  have hd := degree hp 2 0 (by decide) F hf
  obtain ⟨T,ht,tne⟩ := exists_mem_ne hd R
  obtain ⟨ht',hft⟩ := mem_neighbors.mp ht
  have tp : T ∈ P := by
    by_contra hn
    exact tne (unique_avoid hp hthree hc hr ar ht' (ha T ht' hn)).symm
  have sub : neighbors F (parts D 1) ⊆ neighbors T (parts D 1) := by
    intro X hx
    obtain ⟨hx',hfx⟩ := mem_neighbors.mp hx
    have nRx : ¬(R ∩ X).Nonempty := by
      intro h
      obtain ⟨k,hk⟩ := parts_triangle D 0 2 1 (by decide) (by decide) (by decide)
        R hr F hf X hx' ⟨j,hj⟩ h hfx
      obtain ⟨hk',hkx⟩ := mem_inter.mp hk
      have he := card_le_one.mp (parts_thin D 0 2 (by decide) R hr F hf) k hk' j hj
      exact hj' (mem_biUnion.mpr ⟨X,hx',he ▸ hkx⟩)
    have xsub : neighbors X (parts D 0) ⊆ P := by
      intro Y hy
      obtain ⟨hy',hxy⟩ := mem_neighbors.mp hy
      by_contra hn
      have he := unique_avoid hp hthree hc hr ar hy' (ha Y hy' hn)
      exact nRx (by rw [he,inter_comm]; exact hxy)
    have he := eq_of_subset_of_card_le xsub (hle.trans (degree hp 1 0 (by decide) X hx'))
    have tx := (mem_neighbors.mp (show T ∈ neighbors X (parts D 0) by rw [he]; exact tp)).2
    exact mem_neighbors.mpr ⟨hx',by rw [inter_comm]; exact tx⟩
  have hu := common (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
    (by decide) hf ht' hft
  rw [inter_eq_left.mpr sub] at hu
  have := degree hp 2 1 (by decide) F hf
  omega

theorem obstruction (hthree : 3 ≤ (two D).card) (hc : (parts D 2).card = 4)
    (cap : External.Two (flip D)) {z : Vec 3 K} (hz : z ≠ 0)
    (kill : ∀ X ∈ two D, ∀ i ∈ X, i ∈ labels D 2 → W D i *ᵥ z = 0) : False := by
  obtain ⟨P,_,hle,h⟩ := plane cap hz
  exact obstruct hp hthree hc hle fun R hr nr X hx i hir hix hi =>
    h R hr nr i hir (kill X hx i hix hi)

end Witness
end
end MatrixAlgebras.R017773.CommonColumn
