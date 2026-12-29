import MatrixAlgebras.R017773.RaySigns

/-! One direction at each atom now suffices. The five directions and
thirteen-label count can be replaced by projected line capacity and
exclusion of the two-plane configuration. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
variable {d : SquareAlgorithm K 21} {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y)

lemma second_sample (hp : Rich A P) :
    ∃ Q : Setup d A.y, Rich A Q ∧ Q.v ∉ K ∙ P.v := by
  obtain ⟨Q,_,hn⟩ := Line.generic d A.y_ne P.nv
  have near := (valid_near P Q).and (rich_near A P Q hp)
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨hv,hr⟩,ht⟩ := ((near.filter_mono nhdsWithin_le_nhds).and nz).exists
  refine ⟨move P Q t hv,hr hv,fun h => hn ?_⟩
  have h' : P.v + t • Q.v ∈ K ∙ P.v := h
  have hm : t • Q.v ∈ K ∙ P.v := by
    simpa using Submodule.sub_mem _ h' (Submodule.mem_span_singleton_self P.v)
  exact (Submodule.smul_mem_iff _ ht).mp hm

structure Local : Prop where
  rich : Rich A P
  dimension : 5 ≤ Module.finrank K (D d P.v) ∨ Module.finrank K P.Z ≤ 1
  directions : 5 ≤ (rays P).card ∨ Capacity A P
  exceptional : (live P).card ≤ 13 ∨
    ∀ Q : Setup d A.y, Q.v ∉ K ∙ P.v → ¬ Nonempty (Two P Q)

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    ∃ P : Setup d A.y, Local A P

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

variable [CharZero K]

theorem bounds (h : Oriented d) : ShortTotal.Oriented d := by
  intro X B hx hs A
  obtain ⟨P,hp⟩ := h hx hs A
  obtain ⟨Q,hq,hn⟩ := second_sample A P hp.rich
  have hj : P.J.card = 18 := by
    rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple d 1 _ hx]
  have full : Full P := hp.dimension.elim (fun hd => ⟨hj,hp.rich.1,hd⟩)
    (full_of_one P hj hp.rich.1)
  refine ⟨P,Q,hp.rich,hq,hn,full.five,hp.directions.elim id (directions A P hx hs full),?_⟩
  rcases hp.exceptional with small | none
  · exact small
  by_contra! big
  obtain ⟨L⟩ := fork A P Q hx hs hp.rich hq hn full big
  exact none Q hn (L.two hn)

theorem data (h : Data d) : ShortTotal.Data d := fun a =>
  ⟨bounds (h a).1,bounds (h a).2⟩

end
end MatrixAlgebras.R017773.RayDimension
