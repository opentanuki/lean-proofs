import MatrixAlgebras.R017773.ProjectedClasses

/-! Construct the five shortened tests from the support and direction
counts of the first conductor. -/
namespace MatrixAlgebras.R017773.ProjectedStationary
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Line
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

def live : Finset ↥P.J := by
  classical
  exact univ.filter fun i => ∃ w : ↥(values P).range, w.val i ≠ 0

def rays : Finset (Vec 3 K) := by
  classical
  exact (live P).image (direction P)

def cell (a : Vec 3 K) : Support 21 := by
  classical
  exact ((live P).filter fun i => direction P i = a).image Subtype.val

def groups := (rays P).image (cell P)

lemma live_iff (i : P.J) :
    i ∈ live P ↔ ∃ w : ↥(values P).range, w.val i ≠ 0 := by
  classical
  simp [live]

lemma rays_iff (a : Vec 3 K) : a ∈ rays P ↔ ∃ i ∈ live P, direction P i = a := by
  classical
  simp [rays]

lemma cell_iff (a : Vec 3 K) (i : Fin 21) :
    i ∈ cell P a ↔ ∃ j : P.J, j ∈ live P ∧ direction P j = a ∧ j.val = i := by
  classical
  simp [cell,and_assoc]

lemma cell_live {a : Vec 3 K} (ha : a ∈ rays P) : (cell P a).Nonempty := by
  obtain ⟨i,hi,he⟩ := (rays_iff P a).mp ha
  exact ⟨i.val,(cell_iff P _ _).mpr ⟨i,hi,he,rfl⟩⟩

lemma common {a b : Vec 3 K} {i : Fin 21} (ha : i ∈ cell P a) (hb : i ∈ cell P b) : a = b := by
  obtain ⟨k,_,rfl,rfl⟩ := (cell_iff P _ _).mp ha
  obtain ⟨j,_,rfl,hj⟩ := (cell_iff P _ _).mp hb
  exact congrArg _ (Subtype.ext hj.symm)

lemma disjoint_groups : ((groups P : Set (Support 21))).PairwiseDisjoint id := by
  intro A ha B hb hn
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  apply disjoint_left.mpr
  intro i hi hj
  exact hn (congrArg _ (common P hi hj))

lemma group_count : (groups P).card = (rays P).card := by
  apply card_image_of_injOn
  intro a ha b _ he
  obtain ⟨i,hi⟩ := cell_live P ha
  exact common P hi (he ▸ hi)

lemma group_total : (∑ g ∈ groups P, g.card) = (live P).card := by
  have eq : (groups P).biUnion id = (live P).image Subtype.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨A,ha,h⟩ := mem_biUnion.mp hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,_,rfl⟩ := (cell_iff P _ _).mp h
      exact mem_image.mpr ⟨j,hj,rfl⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hr := (rays_iff P _).mpr ⟨j,hj,rfl⟩
      exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨_,hr,rfl⟩,(cell_iff P _ _).mpr ⟨j,hj,rfl,rfl⟩⟩
  have h := card_biUnion (disjoint_groups P)
  rw [eq,card_image_of_injective _ Subtype.val_injective] at h
  exact h.symm


lemma simultaneous [Infinite K] :
    ∃ w : ↥(values P).range, ∀ i ∈ live P, w.val i ≠ 0 := by
  let L := fun i : live P => (LinearMap.proj i.val).comp (values P).range.subtype
  have proper (i : live P) : (L i).ker ≠ ⊤ := by
    intro h
    obtain ⟨w,hw⟩ := (live_iff P _).mp i.property
    exact hw (show w ∈ (L i).ker by rw [h]; exact Submodule.mem_top)
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => (L i).ker) proper
  exact ⟨w,fun i hi => hw ⟨i,hi⟩⟩

lemma supported_closed [Infinite K] (full : Closed P) {a : Vec 3 K} (ha : a ∈ rays P) :
    ∃ C : Mat K, Seen P a C ∧ ∀ i : P.J, gammaForm d i.val C ≠ 0 ↔ i.val ∈ cell P a := by
  obtain ⟨i,hi,rfl⟩ := (rays_iff P _).mp ha
  obtain ⟨w,hw⟩ := simultaneous P
  obtain ⟨y,hy,hz⟩ := masked_closed P full w i
  obtain ⟨C,hC⟩ := y.property
  have entry (j : P.J) : gammaForm d j.val (sum P P.u C) = y.val j := congrFun hC j
  have seen : Seen P (direction P i) (sum P P.u C) := by
    intro j hj
    rw [entry] at hj
    exact by_contra fun hn => hj (hz _ hn)
  refine ⟨_,seen,fun j => ?_⟩
  constructor
  · intro hn
    have hj := seen j hn
    rw [entry] at hn
    exact (cell_iff P _ _).mpr ⟨j,(live_iff P _).mpr ⟨y,hn⟩,hj,rfl⟩
  · intro hj
    obtain ⟨k,hk,hki,he⟩ := (cell_iff P _ _).mp hj
    have eq : k = j := Subtype.ext he
    subst k
    rw [entry,hy j hki]
    exact hw _ hk

lemma supported [Infinite K] (full : Full P) {a : Vec 3 K} (ha : a ∈ rays P) :
    ∃ C : Mat K, Seen P a C ∧ ∀ i : P.J, gammaForm d i.val C ≠ 0 ↔ i.val ∈ cell P a :=
  supported_closed P (closure P full) ha

variable {B : Mat K} {X : Support 21} (A : AtomData d B X)

lemma group [Infinite K] (P : Setup d A.y) (hx : X ∈ parts d 1) (h : Full P)
    (g : groups P) : Nonempty (FixedProducts.Group A g.val) := by
  obtain ⟨a,ha,he⟩ := mem_image.mp g.property
  rw [← he]
  have na : a ≠ 0 := by
    obtain ⟨i,_,h'⟩ := (rays_iff P _).mp ha
    rw [← h']
    exact direction_ne P i
  obtain ⟨C,hc,hs⟩ := supported P h ha
  obtain ⟨t,rfl⟩ := shape P na hc
  have hj := ProjectedWitness.complement A P hx
  have sub : cell P a ⊆ P.J := by
    intro i hi
    obtain ⟨j,_,_,rfl⟩ := (cell_iff P _ _).mp hi
    exact j.property
  refine ⟨⟨a,t,cell_live P ha,by rwa [← hj],?_,?_,?_⟩⟩
  · exact fun i hi => (hs ⟨i,sub hi⟩).mpr hi
  · intro i hi
    by_cases e : i ∈ X
    · exact Or.inr e
    exact Or.inl ((hs ⟨i,by rw [hj]; exact mem_compl.mpr e⟩).mp hi)
  · intro i hi
    exact fixed P h na hc ⟨i,sub hi⟩ ((hs ⟨i,sub hi⟩).mpr hi)

theorem tests [Infinite K] (P : Setup d A.y) (hx : X ∈ parts d 1) (h : Full P)
    (hr : (rays P).card = 5) (hl : (live P).card = 13) :
    Nonempty (FixedProducts.Tests A) :=
  ⟨⟨groups P,disjoint_groups P,(group_count P).trans hr,(group_total P).trans hl,
    fun g => Classical.choice (group A P hx h g)⟩⟩


/-- Residual numerical conditions on one shortened conductor. -/
structure Counts (P : Setup d A.y) : Prop where
  large : 5 ≤ Module.finrank K (D d P.v)
  five : (rays P).card = 5
  thirteen : (live P).card = 13

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    ∃ P Q : Setup d A.y, ProjectedWitness.Rich A P ∧ ProjectedWitness.Rich A Q ∧
      Q.v ∉ K ∙ P.v ∧ Counts A P

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

theorem projection [Infinite K] (h : Oriented d) : ProjectedWitness.Oriented d := by
  intro X B hx hs A
  obtain ⟨P,Q,hp,hq,hn,hc⟩ := h hx hs A
  have hj : P.J.card = 18 := by
    rw [ProjectedWitness.complement A P hx,card_compl,Fintype.card_fin,parts_triple d 1 _ hx]
  exact ⟨tests A P hx ⟨hj,hp.1,hc.large⟩ hc.five hc.thirteen,P,Q,hp,hq,hn⟩

theorem projections [Infinite K] (h : Data d) : ProjectedWitness.Data d :=
  fun a => ⟨projection (h a).1,projection (h a).2⟩

end
end MatrixAlgebras.R017773.ProjectedStationary

