import MatrixAlgebras.R017773.CommonTrace

/-! A two-sample trace argument for a four-vertex part.
Antisymmetrization ensures the two sampled conductor coefficients agree on
every high-rank restriction when the associated W factors are independent.
The low-rank restrictions need no agreement of these coefficients. -/

namespace MatrixAlgebras.R017773.Axes
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few
open MatrixAlgebras.R017773.Alignment MatrixAlgebras.R017773.AtomGraph
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

private def unit (a b : Fin 3) : Mat K :=
  vecMulVec (Pi.single a 1) (Pi.single b 1)

private lemma entry (T : Lift K) (D : Restriction K) (a b : Fin 3) (j : Fin 2) :
    (T * unit (K := K) a b * D) j j = T j a * D b j := by
  rw [unit,Matrix.mul_vecMulVec,vecMulVec_mul]
  simp [Matrix.vecMulVec_apply]

/-- A pair of sampled identities. Their correction matrices are the
two independent rows of P.lift. -/
structure Samples {d : SquareAlgorithm K r} {B : Mat K} {X : Support r}
    {E : AtomData d B X} (P : Conic.Plane d E) where
  c : Fin 2 → Fin r → K
  first : ∀ i ∉ X, ∀ a, P.lift i 1 a = c 0 i * P.restrict i a 0
  second : ∀ i ∉ X, ∀ a, P.lift i 0 a = -(c 1 i * P.restrict i a 1)

section Coefficients
variable {d : SquareAlgorithm K r} {X : Support r} {B : Mat K} {E : AtomData d B X}
variable {P : Conic.Plane d E} (S : Samples P)

def minor (D : Restriction K) (a b : Fin 3) := D a 0 * D b 1 - D b 0 * D a 1

theorem antisymmetric (a b : Fin 3) (j : Fin 2) :
    (∑ i ∈ Xᶜ, ((S.c j i) * minor (P.restrict i) a b) • W d i) =
      P.L * unit a b - P.L * unit b a := by
  let j' : Fin 2 := 1 - j
  rw [← P.diagonal (unit a b) j',← P.diagonal (unit b a) j',← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sub_smul,entry,entry]
  congr 1
  have h := mem_compl.mp hi
  unfold minor j'
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · change _ = P.lift i 1 a * _ - P.lift i 1 b * _
    rw [S.first i h,S.first i h,sub_zero]
    ring
  · change _ = P.lift i 0 a * _ - P.lift i 0 b * _
    rw [S.second i h,S.second i h,sub_self]
    ring

def high (P : Conic.Plane d E) : Support r :=
  Xᶜ.filter fun i => 2 ≤ (P.restrict i).rank

def Independent (P : Conic.Plane d E) : Prop :=
  LinearIndependent K (fun i : high P => W d i.val)

theorem low_minor (D : Restriction K) (hl : D.rank < 2) (a b : Fin 3) : minor D a b = 0 := by
  by_cases hz : D.rank = 0
  · rw [eq_zero_of_rank_zero D hz]
    simp [minor]
  have hr : D.rank = 1 := by omega
  have fac := exists_matrix_rank_factorization D
  rw [hr] at fac
  obtain ⟨L,R,he⟩ := fac
  rw [← he]
  simp [minor,Matrix.mul_apply]
  ring

theorem equal_minors (hi : Independent P) (a b : Fin 3) (i : Fin r) (hx : i ∉ X) :
    (S.c 0 i - S.c 1 i) * minor (P.restrict i) a b = 0 := by
  let f := fun j => (S.c 0 j - S.c 1 j) * minor (P.restrict j) a b
  have term (j) (hj : j ∈ Xᶜ) (hn : j ∉ high P) : f j = 0 := by
    have hr : (P.restrict j).rank < 2 :=
      lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hj,h⟩)
    simp [f, low_minor _ hr]
  by_cases hh : i ∈ high P
  · have eq : (∑ j : high P, f j.val • W d j.val) = 0 := by
      rw [sum_coe_sort (high P) (fun j => f j • W d j)]
      rw [sum_subset (show high P ⊆ Xᶜ from filter_subset _ _)
        (fun j hj hn => by rw [term j hj hn,zero_smul])]
      simp only [f,sub_mul,sub_smul,sum_sub_distrib,antisymmetric,sub_self]
    exact Fintype.linearIndependent_iff.mp hi _ eq ⟨i,hh⟩
  exact term i (mem_compl.mpr hx) hh

include S in
theorem aligned (hi : Independent P) (i : Fin r) (hx : i ∉ X) :
    Aligned (P.restrict i) (P.lift i) := by
  intro s t a b
  dsimp only
  rw [S.first i hx,S.first i hx,S.second i hx,S.second i hx]
  apply sub_eq_zero.mp
  calc
    _ = -(s * t) * ((S.c 0 i - S.c 1 i) * minor (P.restrict i) a b) := by unfold minor; ring
    _ = 0 := by rw [equal_minors S hi a b i hx, mul_zero]

end Coefficients

section Placement
variable {D : SquareAlgorithm K 21} {X : Support 21} {B : Mat K} {E : AtomData D B X}

/-- Only four independent W factors have to occur at the high-rank
restrictions. In particular the fifth outside restriction may be low. -/
structure Setup (E : AtomData D B X) where
  profile : Stationary X (parts D 2)
  geom : Extras.Geometry E profile
  plane : Conic.Plane D E
  points : Fin 5 → Vec 3 K
  span : Conic.Spanning points
  direction : ∀ g ∈ profile.groups, ∃ j, ∀ i ∈ g, ∃ b : Vec 2 K,
    plane.restrict i = vecMulVec (points j) b
  nonzero : ∀ i ∉ X, plane.restrict i ≠ 0
  axes : Samples plane
  four : ∃ I ⊆ high plane, I.card = 4 ∧ LinearIndependent K (fun i : I => W D i.val)

variable (S : Setup E)

lemma high_sub : high S.plane ⊆ Alignment.outside X S.profile.groups := by
  intro i hi
  obtain ⟨hx,hr⟩ := mem_filter.mp hi
  apply mem_compl.mpr
  intro h
  obtain ⟨g,hg,hig⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_left (mem_compl.mp hx))
  obtain ⟨j,hj⟩ := S.direction g hg
  obtain ⟨b,hb⟩ := hj i hig
  rw [hb] at hr
  exact (by decide : ¬ 2 ≤ 1) (hr.trans (Matrix.rank_vecMulVec_le _ _))

def projection (h : Independent S.plane) : Alignment.Projection E where
  profile := S.profile
  geom := S.geom
  plane := S.plane
  points := S.points
  span := S.span
  direction := S.direction
  nonzero := S.nonzero
  align := aligned S.axes h
  high := by
    obtain ⟨I,hi,hc,_⟩ := S.four
    rw [← hc]
    exact card_le_card fun i hm => mem_filter.mpr
      ⟨high_sub S (hi hm), (mem_filter.mp (hi hm)).2⟩

/-- Without independence all five outside labels have rank two. -/
theorem all_high (hx : X ∈ parts D 1) (hc : (parts D 2).card = 4)
    (hd : (neighbors X (parts D 2)).card = 2)
    (hn : ¬ Independent S.plane) : high S.plane = Alignment.outside X S.profile.groups := by
  have hdis : Disjoint X (S.profile.groups.biUnion id) := by
    apply disjoint_left.mpr
    intro i hi hbi
    obtain ⟨g,hg,hig⟩ := mem_biUnion.mp hbi
    by_cases hu : g ∈ Extras.used X (parts D 2)
    · obtain ⟨T,_,rfl⟩ := mem_image.mp hu
      exact (mem_sdiff.mp hig).2 hi
    · have hsz := Extras.unused_three S.profile (by decide : (1 : Fin 3) ≠ 2) hx
        (by omega) hd (mem_sdiff.mpr ⟨hg,hu⟩)
      obtain ⟨a,s,w,T,_⟩ := S.geom.triple g hg hsz
      exact disjoint_left.mp T.disjoint hig hi
  have hbg : (S.profile.groups.biUnion id).card = 13 :=
    (card_biUnion S.geom.disjoint).trans S.profile.total
  apply eq_of_subset_of_card_le (high_sub S)
  rw [Alignment.outside, card_compl, Fintype.card_fin, card_union_of_disjoint hdis, hbg,
    parts_triple D 1 X hx]
  obtain ⟨I,hi,hc,li⟩ := S.four
  by_contra! h
  have eq := eq_of_subset_of_card_le hi (by omega)
  subst I
  exact hn li

include S in
lemma nonzero_input (i : Fin 21) (hi : i ∉ X) :
    ∃ z, E.y ⬝ᵥ z = 0 ∧ U D i *ᵥ z ≠ 0 := by
  by_contra h
  apply S.nonzero i hi
  ext u j
  have hh : U D i *ᵥ S.plane.z j = 0 := by
    by_contra hn
    exact h ⟨_,S.plane.inPlane j,hn⟩
  exact congrFun hh u

end Placement

section Bridge
variable {D : SquareAlgorithm K 21} {X : Support 21}

/-- The single labels of all *other* degree-two sources have a common
column direction. The trace argument does not require the spare group
to differ from a basis direction. -/
theorem other [CharZero K] (hc : (parts D 2).card = 4) (hx : X ∈ two D) (S : Single D X)
    (P : Setup S.E) :
    ∃ a : Vec 3 K, ∀ Y ∈ two D, X ≠ Y → ∀ T : Single D Y, T.E.z T.label ∈ K ∙ a := by
  by_cases hi : Independent P.plane
  · exact CommonTrace.other hc hx S (projection P hi)
  obtain ⟨hX,hd⟩ := mem_filter.mp hx
  have he := Extras.unused_size P.profile (by decide : (1 : Fin 3) ≠ 2) hX
  rw [hc] at he
  obtain ⟨G,hG⟩ := card_eq_one.mp he
  have hg : G ∈ P.profile.groups \ Extras.used X (parts D 2) := by simp [hG]
  have hg3 := Extras.unused_three P.profile (by decide : (1 : Fin 3) ≠ 2) hX (by omega) hd hg
  obtain ⟨a,s,w,L,_⟩ := P.geom.triple G (mem_sdiff.mp hg).1 hg3
  refine ⟨a,?_⟩
  intro Y hy hne T
  have hnot : T.label.val ∉ X := fun h =>
    hne (parts_separate D 1 X hX Y (mem_filter.mp hy).1
      ⟨T.label.val,mem_inter.mpr ⟨h,T.label.property⟩⟩)
  have hmem : T.label.val ∈ G := by
    by_contra hm
    have hout : T.label.val ∈ Alignment.outside X P.profile.groups := by
      apply mem_compl.mpr
      intro hu
      obtain ⟨g,hg',hit⟩ := mem_biUnion.mp ((mem_union.mp hu).resolve_left hnot)
      by_cases h : g ∈ Extras.used X (parts D 2)
      · obtain ⟨F,hf,rfl⟩ := mem_image.mp h
        exact T.outside (mem_biUnion.mpr ⟨F,hf,(mem_sdiff.mp hit).1⟩)
      · have h' : g ∈ P.profile.groups \ Extras.used X (parts D 2) := mem_sdiff.mpr ⟨hg',h⟩
        rw [hG,mem_singleton] at h'
        subst g
        exact hm hit
    rw [← all_high P hX hc hd hi] at hout
    have hr := (mem_filter.mp hout).2
    let R : Restriction K := Matrix.of fun b j => P.plane.z j b
    have he : P.plane.restrict T.label.val = U D T.label.val * R := rfl
    rw [he] at hr
    have hu := hr.trans (Matrix.rank_mul_le_left _ _)
    rw [T.E.first] at hu
    exact (by decide : ¬ 2 ≤ 1) (hu.trans (Matrix.rank_vecMulVec_le _ _))
  obtain ⟨z,hz,hn⟩ := nonzero_input P _ hnot
  have hl := Extras.slice_line S.E L T.label.val hmem z hz
  have hm := Extras.reverse_line hn
    (show U D T.label.val *ᵥ z ∈ K ∙ T.E.z T.label by
      rw [T.E.first,Frame.outer_mulVec]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact Submodule.mem_span_singleton_trans hm hl

def Oriented (D : SquareAlgorithm K 21) : Prop :=
  (parts D 2).card = 4 → External.Two (flip D) ∧
    ∀ X ∈ two D, ∀ S : Single D X, Nonempty (Setup S.E)

theorem few_forward [CharZero K] (hp : Projected D) (h : Oriented D) (hc : (parts D 2).card = 4) :
    (two D).card ≤ 2 := by
  by_contra! hn
  obtain ⟨cap,setup⟩ := h hc
  obtain ⟨X,hx,Y,hy,Z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  obtain ⟨S⟩ := single_of_two hx
  obtain ⟨T⟩ := single_of_two hy
  obtain ⟨P⟩ := setup X hx S
  obtain ⟨Q⟩ := setup Y hy T
  obtain ⟨a,ha⟩ := other hc hx S P
  obtain ⟨b,hb⟩ := other hc hy T Q
  obtain ⟨U'⟩ := single_of_two hz
  let z := U'.E.z U'.label
  have nz : z ≠ 0 := U'.E.z_ne _
  refine CommonColumn.obstruction hp hn hc cap nz ?_
  intro R hr i hi hi'
  obtain ⟨W'⟩ := single_of_two hr
  have hl : z ∈ K ∙ W'.E.z W'.label := by
    by_cases he : X = R
    · subst R
      exact Submodule.mem_span_singleton_trans (hb Z hz hyz U')
        (Extras.reverse_line (W'.E.z_ne _) (hb X hx hxy.symm W'))
    · exact Submodule.mem_span_singleton_trans (ha Z hz hxz U')
        (Extras.reverse_line (W'.E.z_ne _) (ha R hr he W'))
  exact CommonTrace.kill W' hl hi hi'

def Data (D : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart D a) ∧ Oriented (flip (atPart D a))

theorem few [CharZero K] (hp : Projected D) (h : Data D) (a b : Fin 3) (hab : a ≠ b)
    (hc : (parts D b).card = 4) :
    ((parts D a).filter fun X => (neighbors X (parts D b)).card = 2).card ≤ 2 := by
  obtain ⟨hs,ht,hu⟩ := rotated_parts D a
  obtain rfl | rfl : b = a+1 ∨ b = a+1+1 := by omega
  · have hh := few_forward (CommonTrace.projected_atPart hp a) (h a).1
    unfold two at hh
    rw [hs,ht] at hh
    exact hh hc
  · have hh := few_forward (CommonTrace.projected_flip (CommonTrace.projected_atPart hp a)) (h a).2
    unfold two at hh
    rw [flip_source, flip_target, hs, hu] at hh
    exact hh hc

end Bridge
end
end MatrixAlgebras.R017773.Axes
