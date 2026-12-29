import MatrixAlgebras.R017773.ThreePairs

/-! On the support of a full first conductor the projected product
columns are independent, hence so are the second factors in each cell.
With five cells totaling at most thirteen labels the total must be thirteen. -/
namespace MatrixAlgebras.R017773.ShortTotal
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.ProjectedStationary
open MatrixAlgebras.R017773.AtomGraph MatrixAlgebras.R017773.FiveDirections MatrixAlgebras.R017773.Placement
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {X G : Support 21} {B : Mat K}
variable (P : Setup d s)

def normalizedProduct (i : P.J) (k : Fin 3) : Mat K := direction P i k • V d i.val

private def test (B : Mat K) : Mat K →ₗ[K] K where
  toFun V := ∑ i, ∑ j, V i j * B j i
  map_add' := by intros; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; simp [mul_assoc,mul_sum]

lemma product_independent (h : Full P) : LinearIndependent K (normalizedProduct P) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let f : P.X := fun j => c j / (P.u ⬝ᵥ point d P.v j.val)
  have zero : f = 0 := by
    apply ProjectedStationary.independent P h
    intro a B
    have he := congrArg (test B) (congrFun hc a)
    simp only [Finset.sum_apply,Pi.smul_apply,normalizedProduct,Pi.zero_apply,map_sum,map_zero,
      map_smul,smul_eq_mul] at he
    rw [← he]
    apply sum_congr rfl
    intro j _
    change _ = c j * (direction P j a * betaForm d j.val B)
    simp only [direction,Pi.smul_apply,smul_eq_mul,f,div_eq_mul_inv]
    ring
  exact (div_eq_zero_iff.mp (congrFun zero i)).resolve_right (P.generic _ i.property)

lemma independent_V (h : Full P) {a : Vec 3 K} :
    LinearIndependent K (fun i : cell P a => V d i.val) := by
  have info (i : cell P a) : ∃ j : P.J, direction P j = a ∧ j.val = i.val := by
    obtain ⟨j,_,he,hj⟩ := (cell_iff P _ _).mp i.property
    exact ⟨_,he,hj⟩
  choose f hf he using info
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (by rw [← he i,e,he])
  have hi := (product_independent P h).comp f inj
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  funext k
  rw [Pi.zero_apply,← show a k • (∑ i : cell P a, c i • V d i.val) = (0 : Mat K) by rw [hc,smul_zero],
    smul_sum,Finset.sum_apply]
  exact sum_congr rfl fun i _ => by
    simp only [Pi.smul_apply,Function.comp_apply,normalizedProduct,hf,he]
    exact smul_comm _ _ _

variable [Infinite K] (A : AtomData d B X) (P : Setup d A.y)

include A in
lemma slices (hx : X ∈ parts d 1) (full : Full P) (hg : G ∈ groups P) :
    G.Nonempty ∧ ∃ a t, Slice (d := d) X G a t := by
  obtain ⟨H⟩ := group A P hx full ⟨_,hg⟩
  refine ⟨H.live,H.a,H.s,disjoint_left.mpr (fun i hi => mem_compl.mp (H.sub hi)),
    H.active,H.support,?_⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp hg
  exact independent_V P full

def pairs := (groups P).filter (fun g => g.card = 2)

lemma paired (hx : X ∈ parts d 1) (full : Full P) :
    pairs A P ⊆ (neighbors X (parts d 2)).image (fun F => F \ X) := by
  intro G hg
  obtain ⟨hg,htwo⟩ := mem_filter.mp hg
  obtain ⟨_,a,t,T⟩ := slices A P hx full hg
  obtain ⟨F,hf,he⟩ := Shortening.extend A (Line.capacity d le_rfl) T htwo
  refine mem_image.mpr ⟨F,mem_neighbors.mpr ⟨hf,?_⟩,he⟩
  have hh := card_sdiff_add_card_inter F X
  rw [he,htwo,parts_triple d 2 F hf] at hh
  rw [inter_comm]
  exact card_pos.mp (by omega)

lemma cost (hx : X ∈ parts d 1) (full : Full P) (G) (hg : G ∈ groups P) :
    3 ≤ G.card + if G.card = 2 then 1 else 0 := by
  obtain ⟨hn,a,t,T⟩ := slices A P hx full hg
  have h := StationaryRows.budget A T hn
  split <;> omega

lemma budget (hx : X ∈ parts d 1) (full : Full P) :
    (rays P).card * 3 ≤ (live P).card + (pairs A P).card := by
  have h := sum_le_sum (cost A P hx full)
  rw [sum_const,smul_eq_mul,group_count,sum_add_distrib,group_total,← card_filter] at h
  exact h

lemma enough (hx : X ∈ parts d 1) (full : Full P) (five : 5 ≤ (rays P).card)
    (total : (live P).card ≤ 13) : 2 ≤ (neighbors X (parts d 2)).card := by
  have h := (card_le_card (paired A P hx full)).trans card_image_le
  have hb := budget A P hx full
  omega

lemma short (hx : X ∈ parts d 1) (hs : IsSupport d B X) (full : Full P)
    (five : 5 ≤ (rays P).card) (total : (live P).card ≤ 12) :
    groups P ⊆ Extras.used X (parts d 2) := by
  have sub := paired A P hx full
  have h := (card_le_card sub).trans card_image_le
  have hb := budget A P hx full
  have atMost := atMostThree (b := 2) (by decide) hx
  have deg : (neighbors X (parts d 2)).card = 3 := by omega
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (show
      (neighbors X (parts d 2)).card ≤ (pairs A P).card by omega))
  intro G hg
  by_cases two : G.card = 2
  · obtain ⟨F,hf,he⟩ := mem_image.mp (sub (mem_filter.mpr ⟨hg,two⟩))
    exact mem_image.mpr ⟨F,(mem_neighbors.mp hf).1,he⟩
  have size : G.card = 3 := by
    by_contra ne
    have he : 3 < G.card + if G.card = 2 then 1 else 0 := by
      have hG := cost A P hx full G hg
      rw [ite_eq_right two] at hG ⊢
      omega
    have hh := sum_lt_sum (cost A P hx full) ⟨G,hg,he⟩
    rw [sum_const,smul_eq_mul,group_count,sum_add_distrib,group_total,← card_filter] at hh
    unfold pairs at h
    omega
  obtain ⟨_,a,t,T⟩ := slices A P hx full hg
  apply ThreePairs.extend_triple A hs deg T size
  intro F hf
  have pair : F \ X ∈ pairs A P := by rw [eq]; exact mem_image_of_mem _ hf
  obtain ⟨inGroups,card⟩ := mem_filter.mp pair
  have hd : Disjoint (F \ X) G :=
    disjoint_groups P inGroups hg (fun e => two (e ▸ card))
  exact disjoint_left.mpr fun i hi hj =>
    disjoint_left.mp hd (mem_sdiff.mpr ⟨hi,disjoint_left.mp T.disjoint hj⟩) hj

lemma exact_counts (hx : X ∈ parts d 1) (hs : IsSupport d B X) (full : Full P)
    (hd : Degree d) (five : 5 ≤ (rays P).card) (total : (live P).card ≤ 13) :
    Counts A P := by
  have h := (card_le_card (paired A P hx full)).trans card_image_le
  have hb := budget A P hx full
  have hmax := atMostThree (b := 2) (by decide) hx
  refine ⟨full.five,by omega,?_⟩
  by_contra ne
  have sub := short A P hx hs full five (by omega)
  have big : 5 ≤ (parts d 2).card :=
    five.trans ((group_count P).ge.trans ((card_le_card sub).trans card_image_le))
  obtain ⟨E⟩ := FrameMap.atoms d
  have h' := atMostTwo E A.x_ne (Miss d X) sdiff_subset
    (fun F => (perpendicular A hs E F).mp)
  rw [Miss,card_sdiff_of_subset (neighbors_sub _ _)] at h'
  exact no_five (d := d) (by omega) hd

/-- A sufficient hypothesis on counts at a single atom. -/
structure Bounds : Prop where
  full : 5 ≤ Module.finrank K (D d P.v)
  five : 5 ≤ (rays P).card
  total : (live P).card ≤ 13

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    ∃ P Q : Setup d A.y, ProjectedWitness.Rich A P ∧ ProjectedWitness.Rich A Q ∧
      Q.v ∉ K ∙ P.v ∧ Bounds A P

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

lemma full (hx : X ∈ parts d 1) (hp : ProjectedWitness.Rich A P) (b : Bounds A P) : Full P :=
  ⟨by rw [ProjectedWitness.complement A P hx,card_compl,Fintype.card_fin,parts_triple d 1 _ hx],
    hp.1,b.full⟩

lemma forward (h : Oriented d) (X : Support 21) (hx : X ∈ parts d 1) :
    2 ≤ (neighbors X (parts d 2)).card := by
  obtain ⟨B,hs,⟨A⟩⟩ := Frame.b_data hx
  obtain ⟨P,_,hp,_,_,b⟩ := h hx hs A
  exact enough A P hx (full A P hx hp b) b.five b.total

lemma degree (h : Data d) : Degree d := by
  intro a b hab X hx
  obtain ⟨hs,ht,hu⟩ := Few.rotated_parts d a
  obtain rfl | rfl : b = a + 1 ∨ b = a + 1 + 1 := by omega
  · have hh := forward (h a).1 X
    rw [hs,ht] at hh
    exact hh hx
  · have hh := forward (h a).2 X
    rw [Few.flip_source,Few.flip_target,hs,hu] at hh
    exact hh hx

omit [Infinite K] in
lemma rotated (h : Degree d) (a : Fin 3) : Degree (atPart d a) := by
  obtain ⟨hs,ht,hu⟩ := Few.rotated_parts d a
  have rot (b : Fin 3) : parts (atPart d a) b = parts d (a + b + 2) := by
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · rw [hu,show a + 0 + 2 = a + 1 + 1 by omega]
    · rw [hs,show a + 1 + 2 = a by omega]
    · rw [ht,show a + 2 + 2 = a + 1 by omega]
  intro b c hn X
  rw [rot,rot]
  exact h _ _ (by omega) X

omit [Infinite K] in
lemma flipped (h : Degree d) : Degree (Few.flip d) := by
  have flip (b : Fin 3) : parts (Few.flip d) b = parts d (2 - b) := by
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · have hf := Few.flip_target (Few.flip d)
      rw [CommonTrace.flip_flip] at hf
      exact hf.symm
    · exact Few.flip_source d
    · exact Few.flip_target d
  intro b c hn X
  rw [flip,flip]
  exact h _ _ (by omega) X

theorem orientation (h : Oriented d) (hd : Degree d) : ProjectedStationary.Oriented d := by
  intro X B hx hs A
  obtain ⟨P,Q,hp,hq,hn,b⟩ := h hx hs A
  exact ⟨P,Q,hp,hq,hn,exact_counts A P hx hs (full A P hx hp b) hd b.five b.total⟩

theorem counts (h : Data d) : ProjectedStationary.Data d := fun a =>
  ⟨orientation (h a).1 (rotated (degree h) a),
    orientation (h a).2 (flipped (rotated (degree h) a))⟩

end
end MatrixAlgebras.R017773.ShortTotal
