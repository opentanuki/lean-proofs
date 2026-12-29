import MatrixAlgebras.R017773.LineCapacity

/-! If a part contains five atoms, an adjacent part sees triples of
these atoms. Distinct atoms of that part see distinct triples. -/
namespace MatrixAlgebras.R017773.FiveDirections
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.AtomGraph MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.FrameMap
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {a b c : Fin 3}
variable {X Y : Support 21}

lemma upper (hab : a ≠ b) (hx : X ∈ parts d a) :
    (neighbors X (parts d b)).card = (X ∩ labels d b).card := by
  rw [neighbors,card_filter,overlap_count]
  apply sum_congr rfl
  intro F hf
  have h := parts_thin d _ _ hab X hx F hf
  split
  · rename_i hn
    have := card_pos.mpr hn
    omega
  · rename_i hn
    exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).symm

lemma atMostThree (hab : a ≠ b) (hx : X ∈ parts d a) : (neighbors X (parts d b)).card ≤ 3 := by
  rw [upper hab hx]
  exact (card_le_card inter_subset_left).trans (parts_triple d _ _ hx).le

abbrev Miss (d : SquareAlgorithm K 21) (X : Support 21) :=
  parts d 2 \ neighbors X (parts d 2)

lemma perpendicular {B : Mat K} (H : AtomData d B X) (hs : IsSupport d B X)
    (A : Atoms d) (F : Target d) :
    F.val ∈ Miss d X ↔ A.row F ⬝ᵥ H.x = 0 := by
  rw [Miss,mem_sdiff,mem_neighbors,adjacent_iff H (A.data F) hs (A.support F)]
  simp [F.property,Atoms.row,OpenTanuki.dot,dotProduct]

lemma atMostTwo (A : Atoms d) {v : Vec 3 K} (hv : v ≠ 0) (L : AtomGraph.Part (Fin 21))
    (sub : L ⊆ parts d 2) (h : ∀ F : Target d, F.val ∈ L → A.row F ⬝ᵥ v = 0) :
    L.card ≤ 2 := by
  let f := fun g : ↥L => (⟨g.val,sub g.property⟩ : Target d)
  have inj : Function.Injective f := fun _ _ h' =>
    Subtype.ext (congrArg (fun t : Target d => t.val) h')
  have le := FrameMap.rows A (Sections.two le_rfl _) v hv (univ.image f) (by
    intro F hF
    obtain ⟨g,_,rfl⟩ := mem_image.mp hF
    exact h _ g.property)
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le

lemma three (hc : (parts d 2).card = 5) (hx : X ∈ parts d 1) :
    (neighbors X (parts d 2)).card = 3 := by
  obtain ⟨A⟩ := FrameMap.atoms d
  obtain ⟨B,hs,⟨H⟩⟩ := Frame.b_data hx
  have h := atMostTwo A H.x_ne (Miss d X) sdiff_subset
    (fun F => (perpendicular H hs A F).mp)
  rw [Miss,card_sdiff_of_subset (neighbors_sub _ _),hc] at h
  have hu := atMostThree (a := 1) (b := 2) (by decide) hx
  omega

lemma distinct [Infinite K] {B B' : Mat K} (H : AtomData d B X) (H' : AtomData d B' Y)
    (hx : X ∈ parts d 1) (hy : Y ∈ parts d 1)
    (hs : IsSupport d B X) (hs' : IsSupport d B' Y) (hn : X ≠ Y) :
    H'.x ∉ K ∙ H.x := by
  intro he
  have line {L : Support 21} {C : Mat K} (E : AtomData d C L) (h : IsSupport d C L)
      (i) (hi : i ∈ L) (z) : W d i *ᵥ z ∈ K ∙ E.x := by
    have hh := E.last ⟨i,hi⟩
    have nz := (h i).mp hi
    exact Submodule.mem_span_singleton.mpr ⟨(beta d C i)⁻¹ * (E.u ⟨i,hi⟩ ⬝ᵥ z), by
      rw [mul_smul,← Frame.outer_mulVec,← hh,smul_mulVec,inv_smul_smul₀ nz]⟩
  have bound := Line.columns (cycle (cycle d)) le_rfl H.x_ne (X ∪ Y) (by
    intro i hi z
    rw [cycle_U,cycle_V]
    rcases mem_union.mp hi with h | h
    · exact line H hs i h z
    exact Submodule.mem_span_singleton_trans (line H' hs' i h z) he)
  have dis : Disjoint X Y := disjoint_left.mpr fun i hi hj =>
    hn (parts_separate d 1 X hx Y hy ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩)
  rw [card_union_of_disjoint dis,parts_triple d _ _ hx,parts_triple d _ _ hy] at bound
  omega


lemma unique [Infinite K] (hc : (parts d 2).card = 5) (hx : X ∈ parts d 1)
    (hy : Y ∈ parts d 1) (he : neighbors X (parts d 2) = neighbors Y (parts d 2)) :
    X = Y := by
  by_contra hn
  obtain ⟨A⟩ := FrameMap.atoms d
  obtain ⟨B,hs,⟨H⟩⟩ := Frame.b_data hx
  obtain ⟨B',hs',⟨H'⟩⟩ := Frame.b_data hy
  have hdeg := three hc hx
  obtain ⟨F,hf⟩ := card_pos.mp (show 0 < (neighbors X (parts d 2)).card by omega)
  let f : Target d := ⟨F,(mem_neighbors.mp hf).1⟩
  have nz : A.row f ⬝ᵥ H.x ≠ 0 := fun h =>
    (mem_sdiff.mp ((perpendicular H hs A f).mpr h)).2 hf
  let c := (A.row f ⬝ᵥ H'.x) / (A.row f ⬝ᵥ H.x)
  let z := H'.x - c • H.x
  have hz : z ≠ 0 := fun h => distinct H H' hx hy hs hs' hn
    (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩)
  have sub : insert F (Miss d X) ⊆ parts d 2 :=
    insert_subset (mem_neighbors.mp hf).1 sdiff_subset
  have hl := atMostTwo A hz _ sub (by
    intro G hg
    unfold z
    rw [dotProduct_sub,dotProduct_smul]
    rcases mem_insert.mp hg with hit | miss
    · have eq : G = f := Subtype.ext hit
      rw [eq,smul_eq_mul,show c = _ from rfl,div_mul_cancel₀ _ nz,sub_self]
    · have miss' : G.val ∈ Miss d Y := by unfold Miss; rw [← he]; exact miss
      rw [(perpendicular H hs A G).mp miss,(perpendicular H' hs' A G).mp miss',
        smul_zero,sub_self])
  have hout : F ∉ Miss d X := fun h => (mem_sdiff.mp h).2 hf
  rw [card_insert_of_notMem hout,Miss,card_sdiff_of_subset (neighbors_sub _ _),hdeg,hc] at hl
  omega

lemma other (hc : (parts d 2).card = 5) (hx : X ∈ parts d 0) :
    (neighbors X (parts d 2)).card = 3 := by
  let d' := cycle (flip d)
  have src : parts d' 1 = parts d 0 := by
    have h := (rotated_parts (flip d) 2).1
    simpa [atPart,d',flip_target] using h
  have tgt : parts d' 2 = parts d 2 := by
    have h := (rotated_parts (flip d) 2).2.1
    have ht := flip_target (flip d)
    rw [CommonTrace.flip_flip] at ht
    simpa [atPart,d',← ht] using h
  rw [← tgt]
  exact three (by rw [tgt]; exact hc) (by rw [src]; exact hx)

end
end MatrixAlgebras.R017773.FiveDirections

