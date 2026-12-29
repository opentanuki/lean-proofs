import MatrixAlgebras.R017773.StationaryRows

/-! Extension of any shortened pair, using a row-line capacity bound.
The full line bound is used only after proving that every V factor on
the original, unshortened test has its rows on one line. -/
namespace MatrixAlgebras.R017773.Shortening
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Placement
open MatrixAlgebras.R017773.StationaryRows

noncomputable section
variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {B : Mat K} {X G : Support r} {a s : Vec 3 K} (E : AtomData d B X)

/-- At most three V factors have all their rows proportional to s. -/
def Capacity (d : SquareAlgorithm K r) : Prop :=
  ∀ s : Vec 3 K, s ≠ 0 → ∀ I : Support r,
    (∀ i ∈ I, ∀ v : Vec 3 K, s ⬝ᵥ v = 0 → V d i *ᵥ v = 0) → I.card ≤ 3

include E

theorem inside (T : Slice (d := d) X G a s) (hg : G.card = 2) (i : Fin r) (hi : i ∈ G)
    (v : Vec 3 K) (hz : s ⬝ᵥ v = 0) : V d i *ᵥ v = 0 := by
  have ha : a ≠ 0 := by
    intro h; exact T.active i hi (by simp [h,gamma,vecMulVec_apply])
  have hs : s ≠ 0 := by
    intro h; exact T.active i hi (by simp [h,gamma,vecMulVec_apply])
  obtain ⟨j,hj⟩ := nonzero_coord ha
  let u : Vec 3 K := Pi.single j 1
  have hu : u ⬝ᵥ a ≠ 0 := by simpa [u, single_dotProduct] using hj
  let f := (weights d G u a s).comp (row E.y).ker.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz'
    exact Subtype.ext (weight_inj E T u hu hs z.val z.property hz')
  have surj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hker := LinearMap.finrank_range_add_finrank_ker (row E.y)
    have hr := Submodule.finrank_le (row E.y).range
    have he := LinearMap.finrank_range_of_inj hinj
    have hl := Submodule.finrank_le f.range
    simp only [Vec, Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      Module.finrank_self,Fintype.card_coe] at hker hr he hl ⊢
    omega
  obtain ⟨z,hz'⟩ := surj (Pi.single (⟨i,hi⟩ : G) 1)
  have he := source E T u z.val z.property
  change weights d G u a s z.val = _ at hz'
  rw [hz'] at he
  have eq : V d i = (u ⬝ᵥ a) • vecMulVec z.val s := by simpa [Pi.single_apply,ite_smul] using he
  rw [eq,smul_mulVec,Frame.outer_mulVec,hz,zero_smul,smul_zero]

theorem restored (T : Slice (d := d) X G a s) (hg : G.card = 2) (k : X)
    (hk : gamma d k.val (vecMulVec a s) ≠ 0) (v : Vec 3 K) (hz : s ⬝ᵥ v = 0) :
    V d k.val *ᵥ v = 0 := by
  obtain ⟨j,hj⟩ := nonzero_coord E.y_ne
  let z : Vec 3 K := Pi.single j 1
  have hy : E.y ⬝ᵥ z ≠ 0 := by simpa [z,dotProduct_single] using hj
  have he := congrArg (fun M => M *ᵥ v) (residual E T k z)
  have hval (i) (hi : i ∈ G) :
      (wt d (E.u k) z (vecMulVec a s) i • V d i) *ᵥ v = 0 := by
    rw [smul_mulVec,inside E T hg i hi v hz,smul_zero]
  rw [sum_mulVec,sum_eq_zero hval,sub_mulVec,smul_mulVec,Frame.outer_mulVec,hz,
    zero_smul,smul_zero,zero_sub,smul_mulVec] at he
  exact (smul_eq_zero.mp (neg_eq_zero.mp he.symm)).resolve_left (mul_ne_zero hy hk)

theorem extend (cap : Capacity d) (T : Slice (d := d) X G a s) (hg : G.card = 2) :
    ∃ F ∈ parts d 2, F \ X = G := by
  classical
  let F := univ.filter fun i => gamma d i (vecMulVec a s) ≠ 0
  have hF (i) : i ∈ F ↔ gamma d i (vecMulVec a s) ≠ 0 := by simp [F]
  have hs : IsSupport (cycle d) (vecMulVec a s) F := by
    intro i
    simpa [beta,gamma] using hF i
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.card by omega)
  have hn : s ≠ 0 := by
    intro h; exact T.active i hi (by simp [h,gamma,vecMulVec_apply])
  have hm : vecMulVec a s ≠ 0 := by
    intro h; exact T.active i hi (by rw [h]; simp [gamma])
  have hl := slice_weight (cycle d) _ _ hs hm
  have hu := cap s hn F (by
    intro k hk v hz
    have hw := (hF k).mp hk
    rcases T.support k hw with h | h
    · exact inside E T hg k h v hz
    · exact restored E T hg ⟨k,h⟩ hw v hz)
  refine ⟨F,(mem_parts d 2 F).mpr ⟨le_antisymm hu hl,vecMulVec a s,hs⟩,?_⟩
  ext k
  rw [mem_sdiff,hF]
  exact ⟨fun h => (T.support k h.1).resolve_right h.2,
    fun h => ⟨T.active k h,disjoint_left.mp T.disjoint h⟩⟩

variable {C : Mat K} {F : Support r} (L : AtomData (cycle d) C F)

/-- Comparing a shortened group with a full atom. Once the column is
fixed, two or fewer residual labels cannot supply a second row direction. -/
theorem row_agrees (T : Slice (d := d) X G a s) (k : X)
    (hk : E.u k ⬝ᵥ a ≠ 0) (hs : (insert k.val G \ F).card ≤ 2) : s ∈ K ∙ L.y := by
  apply Extras.vector_in_line L.y_ne
  intro v hv
  rw [dotProduct_comm] at hv ⊢
  by_contra hn
  let J := insert k.val G \ F
  let f (i : Fin r) := row (E.u k ᵥ* U d i)
  have detects (z : Vec 3 K) (h : ∀ i ∈ J, f i z = 0) : z = 0 := by
    have eq : (∑ i ∈ insert k.val G, wt d (E.u k) z (vecMulVec a s) i • V d i) =
        (E.u k ⬝ᵥ a) • vecMulVec z s := by
      have hout : k.val ∉ G := disjoint_right.mp T.disjoint k.property
      rw [sum_insert hout,residual E T k z]
      unfold wt
      rw [dual_entry,ite_eq_left rfl,one_mul,add_sub_cancel]
    have hz := congrArg (fun M => M *ᵥ v) eq
    rw [sum_mulVec,smul_mulVec,Frame.outer_mulVec] at hz
    have zero (i) (hi : i ∈ insert k.val G) :
        (wt d (E.u k) z (vecMulVec a s) i • V d i) *ᵥ v = 0 := by
      rw [smul_mulVec]
      by_cases hif : i ∈ F
      · have he : V d i = vecMulVec (L.z ⟨i,hif⟩) L.y := L.first ⟨i,hif⟩
        rw [he,Frame.outer_mulVec,hv,zero_smul,smul_zero]
      · have he : (E.u k ᵥ* U d i) ⬝ᵥ z = 0 := h i (mem_sdiff.mpr ⟨hi,hif⟩)
        rw [wt,Matrix.dotProduct_mulVec,he,zero_mul,zero_smul]
    rw [sum_eq_zero zero] at hz
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_left hk)).resolve_left hn
  obtain ⟨S,hS,hc,_⟩ := exists_eval_basis_in J f detects
  have hle := (card_le_card hS).trans hs
  rw [hc] at hle
  simp [Vec,Module.finrank_fintype_fun_eq_card] at hle

/-- The projected line capacity before selecting stationary groups. -/
def ProjectedCapacity (E : AtomData d B X) : Prop :=
  ∀ a : Vec 3 K, a ≠ 0 → ∀ I : Support r, I ⊆ Xᶜ →
    (∀ i ∈ I, ∀ z, E.y ⬝ᵥ z = 0 → U d i *ᵥ z ∈ K ∙ a) → I.card ≤ 4

omit E in
lemma full_line (hs : IsSupport (cycle d) C F) (i : Fin r) (hi : i ∈ F) (z : Vec 3 K) :
    U d i *ᵥ z ∈ K ∙ L.x := by
  have he := L.last ⟨i,hi⟩
  rw [cycle_W] at he
  have hn := (hs i).mp hi
  refine Submodule.mem_span_singleton.mpr
    ⟨(beta (cycle d) C i)⁻¹ * (L.u ⟨i,hi⟩ ⬝ᵥ z),?_⟩
  rw [mul_smul,← Frame.outer_mulVec,← he,smul_mulVec,inv_smul_smul₀ hn]

include L in
theorem overlap (cap : ProjectedCapacity E) (hs : IsSupport (cycle d) C F)
    (hf : F.card = 3) (T : Slice (d := d) X G a s)
    (hit : ∃ i ∈ F ∩ G, ∃ z, E.y ⬝ᵥ z = 0 ∧ U d i *ᵥ z ≠ 0) : F \ X = G := by
  obtain ⟨i,hi,z,hz,hn⟩ := hit
  obtain ⟨hif,hig⟩ := mem_inter.mp hi
  have h₁ := Extras.slice_line E T i hig z hz
  have h₂ := full_line L hs i hif z
  have ha := Submodule.mem_span_singleton_trans (Extras.reverse_line hn h₁) h₂
  have hh := Submodule.mem_span_singleton_trans (Extras.reverse_line hn h₂) h₁
  have na : a ≠ 0 := by
    intro h; exact T.active i hig (by simp [gamma,h,vecMulVec_apply])
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
  have nc : c ≠ 0 := by intro h; apply na; rw [← hc,h,zero_smul]
  have hbound : (G ∪ (F \ X)).card ≤ 4 := by
    apply cap a na
    · intro j hj
      apply mem_compl.mpr
      rcases mem_union.mp hj with h | h
      · exact disjoint_left.mp T.disjoint h
      · exact (mem_sdiff.mp h).2
    · intro j hj v hv
      rcases mem_union.mp hj with h | h
      · exact Extras.slice_line E T j h v hv
      · exact Submodule.mem_span_singleton_trans (full_line L hs j (mem_sdiff.mp h).1 v) hh
  obtain ⟨k,hk⟩ := E.detect a na
  have hk' : E.u k ⬝ᵥ a ≠ 0 := hk
  have hsub : F ∪ insert k.val G ⊆ insert k.val (G ∪ (F \ X)) := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · by_cases hx : j ∈ X
      · obtain ⟨b,_,hb⟩ := link_direction E L hs ⟨j,hx⟩ h
        have he : k = ⟨j,hx⟩ := by
          by_contra hn'
          have zero : E.u k ⬝ᵥ E.z ⟨j,hx⟩ = 0 := (E.dual _ _).trans (ite_eq_right hn')
          apply hk'
          rw [← hc,hb,dotProduct_smul,dotProduct_smul,zero,smul_zero,smul_zero]
        exact mem_insert.mpr (Or.inl (congrArg Subtype.val he).symm)
      · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨h,hx⟩))
    · exact insert_subset_insert k.val subset_union_left h
  have hsize := (card_le_card hsub).trans (card_insert_le _ _)
  have hsd : (insert k.val G \ F).card ≤ 2 := by
    rw [union_comm] at hsize
    have he := card_union_add_card_inter (insert k.val G) F
    have he' := card_sdiff_add_card_inter (insert k.val G) F
    omega
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (row_agrees E L T k hk' hsd)
  have ns : s ≠ 0 := by
    intro h; exact T.active i hig (by simp [gamma,h,vecMulVec_apply])
  have nb : b ≠ 0 := by intro h; apply ns; rw [← hb,h,zero_smul]
  have eq : vecMulVec a s = (c*b) • C := by
    refine Eq.trans ?_ (congrArg ((c*b) • ·) L.test.symm)
    rw [← hc,← hb]
    ext; simp [vecMulVec_apply]; ring
  have active (j : Fin r) : gamma d j (vecMulVec a s) ≠ 0 ↔ j ∈ F := by
    rw [hs]
    have he : beta (cycle d) C j = gamma d j C := by simp [beta,gamma]
    change External.gammaForm d j (vecMulVec a s) ≠ 0 ↔ _
    rw [eq,map_smul,he,smul_eq_mul]
    change c * b * gamma d j C ≠ 0 ↔ _
    simp [nc,nb]
  ext j
  rw [mem_sdiff,← active]
  exact ⟨fun h => (T.support j h.1).resolve_right h.2,
    fun h => ⟨T.active j h,disjoint_left.mp T.disjoint h⟩⟩

omit E
section Count
variable {D : SquareAlgorithm K 21} {Y : Support 21} {B' : Mat K}
variable {A : AtomData D B' Y}

structure Input (A : AtomData D B' Y) where
  groups : AtomGraph.Part (Fin 21)
  disjoint : (groups : Set (Support 21)).PairwiseDisjoint id
  five : groups.card = 5
  total : ∑ g ∈ groups, g.card = 13
  live : ∀ g ∈ groups, g.Nonempty
  carrier : ∀ g ∈ groups, ∃ a s, Slice (d := D) Y g a s
  pair : Sampling.Pair A
  regular : Response.Regular pair
  columns : ProjectedCapacity A

/-- A projected label lying on one line cannot be high. -/
lemma low {Q : Sampling.Pair A} {i : Fin 21} {a : Vec 3 K}
    (h : ∀ z, A.y ⬝ᵥ z = 0 → U D i *ᵥ z ∈ K ∙ a) : i ∉ Response.high Q := by
  intro hi
  have he (j : Fin 2) : ∃ t : K, t • a = U D i *ᵥ Q.z j := by
    apply Submodule.mem_span_singleton.mp
    apply h
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact Q.left.inPlane
    · exact Q.right.inPlane
  choose b hb using he
  have eq : Q.restrict i = vecMulVec a b := by
    ext u j
    change (U D i *ᵥ Q.z j) u = a u * b j
    rw [← hb,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hr := (mem_filter.mp hi).2
  rw [eq] at hr
  exact (by decide : ¬ 2 ≤ 1) (hr.trans (rank_vecMulVec_le _ _))

variable (P : Input A)

/-- With four high labels, every three-label target must meet a group
away from the source. -/
lemma meets (hy : Y ∈ parts D 1) {F : Support 21} (hf : F ∈ parts D 2) :
    ∃ G ∈ P.groups, ∃ i ∈ F ∩ G, i ∉ Y := by
  obtain ⟨J,hj,hc,_⟩ := Response.independent_high P.pair P.regular hy
  let T := P.groups.biUnion id
  have ht : T.card = 13 := (card_biUnion P.disjoint).trans P.total
  have hjt : Disjoint J T := by
    apply disjoint_left.mpr
    intro i hi hit
    obtain ⟨G,hg,hig⟩ := mem_biUnion.mp hit
    obtain ⟨a,s,S⟩ := P.carrier G hg
    exact low (Extras.slice_line A S i hig) (hj hi)
  have sub : J ∪ T ⊆ Yᶜ := by
    apply union_subset (hj.trans (filter_subset _ _))
    intro i hi
    obtain ⟨G,hg,hig⟩ := mem_biUnion.mp hi
    obtain ⟨a,s,S⟩ := P.carrier G hg
    exact mem_compl.mpr (disjoint_left.mp S.disjoint hig)
  have left : (Yᶜ \ (J ∪ T)).card = 1 := by
    rw [card_sdiff_of_subset sub,card_compl,Fintype.card_fin,parts_triple D 1 _ hy,
      card_union_of_disjoint hjt,hc,ht]
  obtain ⟨C,hC,⟨L⟩⟩ := Frame.c_data hf
  by_contra h
  have hs : F \ Y ⊆ Yᶜ \ (J ∪ T) := by
    intro i hi
    obtain ⟨hif,hiy⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨mem_compl.mpr hiy,?_⟩
    intro hu
    rcases mem_union.mp hu with hJ | hT
    · exact low (fun z _ => full_line L hC i hif z) (hj hJ)
    · obtain ⟨G,hg,hig⟩ := mem_biUnion.mp hT
      exact h ⟨G,hg,i,mem_inter.mpr ⟨hif,hig⟩,hiy⟩
  have hb := card_le_card hs
  have hle := parts_thin D 2 1 (by decide) F hf Y hy
  have he := card_sdiff_add_card_inter F Y
  rw [parts_triple D 2 F hf] at he
  omega

def family (cap : Capacity D) (hy : Y ∈ parts D 1) (P : Input A) : Family D Y where
  groups := P.groups
  disjoint := P.disjoint
  five := P.five
  total := P.total
  live := P.live
  carrier := P.carrier
  shorten := by
    intro F hf
    obtain ⟨G,hg,i,hi,hiy⟩ := meets P hy hf
    obtain ⟨C,hC,⟨L⟩⟩ := Frame.c_data hf
    obtain ⟨a,s,T⟩ := P.carrier G hg
    rw [overlap A L P.columns hC (parts_triple D 2 F hf) T
      ⟨i,hi,_,P.pair.left.inPlane,P.regular.generic i hiy⟩]
    exact hg
  extend := by
    intro G hg hsize
    obtain ⟨a,s,T⟩ := P.carrier G hg
    exact extend A cap T hsize

end Count

section Combined
variable {D : SquareAlgorithm K 21}

/-- Neither a shortening rule nor a pair-extension rule is an input. -/
def Oriented (D : SquareAlgorithm K 21) : Prop :=
  Capacity D ∧
  ((parts D 2).card = 4 → External.Two (Few.flip D) ∧ FrameMap.Planes D) ∧
  ∀ {X B}, X ∈ parts D 1 → IsSupport D B X → ∀ A : AtomData D B X, Nonempty (Input A)

def Data (D : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart D a) ∧ Oriented (Few.flip (atPart D a))

theorem families (h : Oriented D) : StationaryRows.Families D := by
  intro X hx
  obtain ⟨B,hs,⟨E⟩⟩ := Frame.b_data hx
  obtain ⟨P⟩ := h.2.2 hx hs E
  exact ⟨family h.1 hx P⟩

theorem samples (h : Oriented D) : StationaryRows.Samples D := by
  intro hc
  refine ⟨(h.2.1 hc).1,(h.2.1 hc).2,?_⟩
  intro X hx S
  obtain ⟨P⟩ := h.2.2 (mem_filter.mp hx).1 S.supp S.E
  exact ⟨P.pair,P.regular⟩

theorem data (h : Data D) : StationaryRows.Data D where
  families a := ⟨families (h a).1,families (h a).2⟩
  samples a := ⟨samples (h a).1,samples (h a).2⟩

end Combined

end
end MatrixAlgebras.R017773.Shortening
