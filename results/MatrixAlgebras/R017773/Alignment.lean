import MatrixAlgebras.R017773.Conic

/-! Projective alignment of the restricted column and the alternating row.
Three tests, at the two coordinate vectors and their sum, suffice to recover
the two possible shapes needed by the partial trace argument. -/

namespace MatrixAlgebras.R017773.Alignment
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.AtomGraph

noncomputable section

variable {K : Type*} [Field K] {r : ℕ}

/-- All two by two minors vanish. Either argument may be zero. -/
def Parallel (x y : Vec 3 K) : Prop := ∀ i j, x i * y j = x j * y i

theorem in_line {x y : Vec 3 K} (h : Parallel x y) (hx : x ≠ 0) :
    ∃ c : K, y = c • x := by
  obtain ⟨i,hi⟩ := nonzero_coord hx
  refine ⟨y i / x i, ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exact (mul_comm _ _).trans ((h i j).trans (mul_comm _ _))

/-- For a projected direction (s,t), the corresponding row is (-t,s). -/
def Aligned (D : Restriction K) (T : Lift K) : Prop :=
  ∀ s t : K, Parallel (fun a => s * D a 0 + t * D a 1)
    (fun a => s * T 1 a - t * T 0 a)

private theorem axes {D : Restriction K} {T : Lift K} (h : Aligned D T) :
    Parallel (fun i => D i 0) (fun i => T 1 i) ∧
    Parallel (fun i => D i 1) (fun i => -(T 0 i)) ∧
    Parallel (fun i => D i 0 + D i 1) (fun i => T 1 i - T 0 i) := by
  exact ⟨by simpa using h 1 0, by simpa using h 0 1, by simpa using h 1 1⟩

private lemma rank_one_when_parallel {D : Restriction K}
    (h : Parallel (fun i => D i 0) (fun i => D i 1)) : D.rank ≤ 1 := by
  by_cases hz : (fun i => D i 0) = 0
  · have he : D = vecMulVec (fun i => D i 1) ![0,1] := by
      ext i j
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simpa [vecMulVec_apply] using congrFun hz i
      · simp [vecMulVec_apply]
    rw [he]
    exact rank_vecMulVec_le _ _
  obtain ⟨c,hc⟩ := in_line h hz
  have he : D = vecMulVec (fun i => D i 0) ![1,c] := by
    ext i j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp [vecMulVec_apply]
    · simpa [vecMulVec_apply,mul_comm] using congrFun hc i
  rw [he]
  exact rank_vecMulVec_le _ _

/-- On a rank-two restriction, alignment forces one constant alternating
multiple of the transpose of the restriction. -/
theorem alternating {D : Restriction K} {T : Lift K}
    (h : Aligned D T) (hr : 2 ≤ D.rank) : AlternatingLift D T := by
  have hn : ¬ Parallel (fun i => D i 0) (fun i => D i 1) :=
    fun hp => (Nat.not_succ_le_self 1) (hr.trans (rank_one_when_parallel hp))
  obtain ⟨h₀,h₁,hs⟩ := axes h
  have ha : (fun i => D i 0) ≠ 0 := by
    intro hz
    apply hn
    rw [hz]
    intro i j; simp
  have hb : (fun i => D i 1) ≠ 0 := by
    intro hz
    apply hn
    rw [hz]
    intro i j; simp
  obtain ⟨c,hc⟩ := in_line h₀ ha
  obtain ⟨e,he⟩ := in_line h₁ hb
  have hca (i) : T 1 i = c * D i 0 := congrFun hc i
  have heb (i) : -(T 0 i) = e * D i 1 := congrFun he i
  have ht : c = e := by
    by_contra hne
    apply hn
    intro i j
    have hh := hs i j
    dsimp only at hh
    rw [sub_eq_add_neg, sub_eq_add_neg, hca, hca, heb, heb] at hh
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (e - c) * (D i 0 * D j 1 - D j 0 * D i 1) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (Ne.symm hne))
    calc
      _ = (D i 0 + D i 1) * (c * D j 0 + e * D j 1) -
          (D j 0 + D j 1) * (c * D i 0 + e * D i 1) := by ring
      _ = 0 := sub_eq_zero.mpr hh
  subst e
  refine ⟨-c,?_,?_⟩
  · intro i; rw [neg_mul, ← heb, neg_neg]
  · intro i; rw [neg_mul, neg_neg, hca]

/-- On a nonzero rank-one restriction both rows of the lift belong to
the same projective line as the given column. -/
theorem stationary {a : Vec 3 K} {b : Vec 2 K} {T : Lift K}
    (h : Aligned (vecMulVec a b) T) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u : Vec 2 K, T = vecMulVec u a := by
  have hp (s t : K) (hn : s * b 0 + t * b 1 ≠ 0) :
      Parallel a (fun i => s * T 1 i - t * T 0 i) := by
    intro i j
    apply mul_left_cancel₀ hn
    have hh := h s t i j
    simp only [vecMulVec_apply] at hh
    calc
      _ = (s * (a i * b 0) + t * (a i * b 1)) * (s * T 1 j - t * T 0 j) := by ring
      _ = _ := hh
      _ = _ := by ring
  have hb' : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra! h0
    apply hb
    funext k
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact h0.1
    · exact h0.2
  have p₀ (h0 : b 0 ≠ 0) : Parallel a (fun i => T 1 i) := by
    simpa using hp 1 0 (by simpa using h0)
  have p₁ (h1 : b 1 ≠ 0) : Parallel a (fun i => T 0 i) := by
    intro i j
    simpa using hp 0 1 (by simpa using h1) i j
  have ps (h1 : b 0 + b 1 ≠ 0) : Parallel a (fun i => T 1 i - T 0 i) := by
    simpa using hp 1 1 (by simpa using h1)
  have h₀ : Parallel a (fun i => T 0 i) := by
    by_cases hz : b 1 = 0
    · have hx := hb'.resolve_right (not_not.mpr hz)
      intro i j
      have he := ps (by simpa [hz] using hx) i j
      dsimp only at he
      rw [mul_sub, mul_sub, p₀ hx i j] at he
      simpa using he
    · exact p₁ hz
  have h₁ : Parallel a (fun i => T 1 i) := by
    by_cases hz : b 0 = 0
    · have hx := hb'.resolve_left (not_not.mpr hz)
      intro i j
      have he := ps (by simpa [hz] using hx) i j
      dsimp only at he
      rw [mul_sub, mul_sub, h₀ i j] at he
      simpa using he
    · exact p₀ hz
  obtain ⟨c,hc⟩ := in_line h₀ ha
  obtain ⟨e,he⟩ := in_line h₁ ha
  refine ⟨![c,e],?_⟩
  ext j i
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact congrFun hc i
  · exact congrFun he i

section BasisMiss

/-- A capacity assumption on column lines, in one orientation. -/
def LineCap (d : SquareAlgorithm K r) : Prop :=
  ∀ (a : Vec 3 K), a ≠ 0 → ∀ J : Support r,
    (∀ i ∈ J, ∀ z, U d i *ᵥ z ∈ K ∙ a) → J.card ≤ 3

variable {d : SquareAlgorithm K r} {X G : Support r} {B : Mat K}
variable {a s : Vec 3 K} (E : AtomData d B X)

private lemma scalar_mul (u v z : Vec 3 K) :
    vecMulVec u v *ᵥ z = (v ⬝ᵥ z) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- A shortened triple cannot lie on a basis direction of its source atom.
Otherwise the original three matrices and the basis label all have columns
on the same line. -/
theorem miss_basis (cap : LineCap d) (hs : IsSupport d B X)
    (T : Placement.Slice (d := d) X G a s) (hsize : G.card = 3) (k : X) :
    E.z k ∉ K ∙ a := by
  intro hk
  have hrev := Extras.reverse_line (E.z_ne k) hk
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hrev
  have ha : a ≠ 0 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.card by omega)
    intro h
    exact T.active i hi (by simp [h,gamma,vecMulVec_apply])
  have hX (i : X) (u z : Vec 3 K) (hu : u ⬝ᵥ a = 0) :
      Placement.wt d u z (vecMulVec a s) i = 0 := by
    unfold Placement.wt
    by_cases hki : i = k
    · subst i
      obtain ⟨e,he⟩ := Submodule.mem_span_singleton.mp hk
      rw [E.first, scalar_mul, ← he, dotProduct_smul, dotProduct_smul, hu, smul_zero,
        smul_zero, zero_mul]
    · have hh := Placement.scaled_gamma d (E.last i) a s
      have hz : E.u i ⬝ᵥ E.z k = 0 := by
        change OpenTanuki.dot (E.u i) (E.z k) = 0
        exact (E.dual i k).trans (ite_eq_right hki)
      rw [← hc, dotProduct_smul, hz, smul_zero, zero_mul] at hh
      have hz' := (mul_eq_zero.mp hh).resolve_left ((hs _).mp i.property)
      rw [← hc,hz',mul_zero]
  have hG (j : Fin r) (hj : j ∈ G) (z : Vec 3 K) : U d j *ᵥ z ∈ K ∙ a := by
    apply Extras.vector_in_line ha
    intro u hu
    let t := fun i => Placement.wt d u z (vecMulVec a s) i • V d i
    have eq : (∑ i : G, Placement.wt d u z (vecMulVec a s) i.val • V d i.val) = 0 := by
      rw [sum_coe_sort G t]
      rw [sum_subset (subset_univ G) (fun i _ hi => ?_)]
      · exact (Placement.contraction d u z a s).trans (by rw [hu, zero_smul])
      dsimp [t]
      by_cases h : gamma d i (vecMulVec a s) = 0
      · simp [Placement.wt,h]
      · have h₁ := (T.support i h).resolve_left hi
        rw [hX ⟨i,h₁⟩ u z hu,zero_smul]
    have hw := Fintype.linearIndependent_iff.mp T.independent _ eq ⟨j,hj⟩
    exact (mul_eq_zero.mp hw).resolve_right (T.active j hj)
  have hle := cap a ha (insert k.val G) (by
    intro i hi z
    obtain rfl | hj := mem_insert.mp hi
    · rw [E.first, scalar_mul]
      exact Submodule.smul_mem _ _ hk
    · exact hG i hj z)
  have hout : k.val ∉ G := disjoint_right.mp T.disjoint k.property
  rw [card_insert_of_notMem hout,hsize] at hle
  omega

end BasisMiss

section Projection
variable {d : SquareAlgorithm K 21} {X G : Support 21} {B : Mat K} {E : AtomData d B X}

def outside (X : Support 21) (Y : AtomGraph.Part (Fin 21)) : Support 21 :=
  (X ∪ Y.biUnion id)ᶜ

/-- Geometric input prior to the conic construction. Every stationary
group uses one prescribed column, and alignment holds identically on the
plane. The test is linearized by the two correction matrices in plane. -/
structure Projection (E : AtomData d B X) where
  profile : Stationary X (parts d 2)
  geom : Extras.Geometry E profile
  plane : Conic.Plane d E
  points : Fin 5 → Vec 3 K
  span : Conic.Spanning points
  direction : ∀ g ∈ profile.groups, ∃ j, ∀ i ∈ g, ∃ b : Vec 2 K,
    plane.restrict i = vecMulVec (points j) b
  nonzero : ∀ i ∉ X, plane.restrict i ≠ 0
  align : ∀ i ∉ X, Aligned (plane.restrict i) (plane.lift i)
  high : 4 ≤ ((outside X profile.groups).filter fun i => 2 ≤ (plane.restrict i).rank).card

variable (P : Projection E)

/-- The five stationary groups use thirteen of the eighteen shortened labels. -/
lemma outside_five (hx : X ∈ parts d 1) (hc : (parts d 2).card = 4)
    (hd : (neighbors X (parts d 2)).card = 2) :
    (outside X P.profile.groups).card = 5 := by
  have hdis : Disjoint X (P.profile.groups.biUnion id) := by
    apply disjoint_left.mpr
    intro i hi hbi
    obtain ⟨g,hg,hig⟩ := mem_biUnion.mp hbi
    by_cases hu : g ∈ Extras.used X (parts d 2)
    · obtain ⟨T,_,rfl⟩ := mem_image.mp hu
      exact (mem_sdiff.mp hig).2 hi
    · have hsz := Extras.unused_three P.profile (by decide : (1 : Fin 3) ≠ 2) hx
        (by omega) hd (mem_sdiff.mpr ⟨hg,hu⟩)
      obtain ⟨a,s,w,T,_⟩ := P.geom.triple g hg hsz
      exact disjoint_left.mp T.disjoint hig hi
  have hbg : (P.profile.groups.biUnion id).card = 13 :=
    (card_biUnion P.geom.disjoint).trans P.profile.total
  rw [outside, card_compl, Fintype.card_fin, card_union_of_disjoint hdis, hbg,
    parts_triple d 1 X hx]

include P in
lemma nonzero_input (i : Fin 21) (hi : i ∉ X) :
    ∃ z, E.y ⬝ᵥ z = 0 ∧ U d i *ᵥ z ≠ 0 := by
  by_contra h
  apply P.nonzero i hi
  ext u j
  have hh : U d i *ᵥ P.plane.z j = 0 := by
    by_contra hn
    exact h ⟨_,P.plane.inPlane j,hn⟩
  exact congrFun hh u

lemma build_profile (hx : X ∈ parts d 1) (hc : (parts d 2).card = 4)
    (hd : (neighbors X (parts d 2)).card = 2)
    (hg : P.profile.groups \ Extras.used X (parts d 2) = {G}) :
    Nonempty (Conic.Profile P.plane G) := by
  refine ⟨⟨P.points,P.span,outside X P.profile.groups,outside_five P hx hc hd,
    ?_,?_,P.high,?_⟩⟩
  · intro i hi nh hm
    apply mem_compl.mpr
    intro hu
    obtain ⟨g,hg',hig⟩ := mem_biUnion.mp ((mem_union.mp hu).resolve_left hi)
    by_cases h : g ∈ Extras.used X (parts d 2)
    · obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      exact nh (mem_biUnion.mpr ⟨T,ht,(mem_sdiff.mp hig).1⟩)
    · have h' : g ∈ P.profile.groups \ Extras.used X (parts d 2) := mem_sdiff.mpr ⟨hg',h⟩
      rw [hg,mem_singleton] at h'
      subst g
      exact hm hig
  · intro i hi ho
    have hu := not_not.mp (mt mem_compl.mpr ho)
    obtain ⟨g,hg',hig⟩ := mem_biUnion.mp ((mem_union.mp hu).resolve_left hi)
    obtain ⟨j,hj⟩ := P.direction g hg'
    obtain ⟨b,hb⟩ := hj i hig
    have hn := P.nonzero i hi
    have ha : P.points j ≠ 0 := by
      intro h; apply hn; rw [hb,h]; ext; simp [vecMulVec_apply]
    have hb' : b ≠ 0 := by
      intro h; apply hn; rw [hb,h]; ext; simp [vecMulVec_apply]
    have hp := P.align i hi
    rw [hb] at hp
    obtain ⟨u,he⟩ := stationary hp ha hb'
    exact ⟨j,b,u,hb,he⟩
  · intro i hi hr
    have hn : i ∉ X := fun h => mem_compl.mp hi (mem_union_left _ h)
    exact alternating (P.align i hn) hr

end Projection

section Bridge
variable {d : SquareAlgorithm K 21} {X : Support 21} {B : Mat K} {E : AtomData d B X}

/-- A unique spare triple occurs when there are four targets and two
neighbors. The size and support of that triple now follow by counting. -/
theorem local_data (cap : LineCap d) (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (hc : (parts d 2).card = 4) (hd : (neighbors X (parts d 2)).card = 2)
    (P : Projection E) : Nonempty (Conic.Local E) := by
  have he := Extras.unused_size P.profile (by decide : (1 : Fin 3) ≠ 2) hx
  rw [hc] at he
  obtain ⟨G,hG⟩ := Finset.card_eq_one.mp he
  have hg : G ∈ P.profile.groups \ Extras.used X (parts d 2) := by simp [hG]
  have hg3 := Extras.unused_three P.profile (by decide : (1 : Fin 3) ≠ 2) hx (by omega) hd hg
  obtain ⟨a,s,w,T,_⟩ := P.geom.triple G (mem_sdiff.mp hg).1 hg3
  obtain ⟨H⟩ := build_profile P hx hc hd hG
  exact ⟨⟨G,a,s,T,(fun k _ => miss_basis E cap hs T hg3 k),
     (fun j hj => nonzero_input P j (disjoint_left.mp T.disjoint hj)),P.plane,H⟩⟩

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  (parts d 2).card = 4 → LineCap d ∧
    ∀ X ∈ Few.two d, ∀ S : Few.Single d X, Nonempty (Projection S.E)

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

theorem oriented (h : Oriented d) : Conic.Oriented d := by
  intro hc X hx S
  obtain ⟨cap,geom⟩ := h hc
  obtain ⟨P⟩ := geom X hx S
  exact local_data cap S.supp (mem_filter.mp hx).1 hc (mem_filter.mp hx).2 P

theorem data (h : Data d) : Conic.Data d :=
  fun a => ⟨oriented (h a).1, oriented (h a).2⟩

end Bridge

end
end MatrixAlgebras.R017773.Alignment
