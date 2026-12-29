import MatrixAlgebras.R017773.AtomMultiplicity

/-! Four or more stationary directions in the two-word case. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)

lemma row_of_closed (cl : Closed P) {a : Vec 3 K} (ha : a ∈ rays P) :
    ∃ t, t ≠ 0 ∧ RayTest P a t ∧ Seen P a (vecMulVec a t) := by
  obtain ⟨M,hm,he⟩ := supported_closed P cl ha
  obtain ⟨t,rfl⟩ := shape P (ray_ne ha) hm
  refine ⟨t,?_,he,hm⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := (rays_iff P _).mp ha
  apply (he i).mpr ((cell_iff P _ _).mpr ⟨i,hi,rfl,rfl⟩)
  rw [h,vecMulVec_zero,map_zero]

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P : Setup d A.y) {Q : Setup d A.y}

lemma hits (hx : X ∈ parts d 1) (hs : IsSupport d B X) (H : Weak P Q)
    (w : ↥(values P).range) (i j : P.J) (hi : w.val i ≠ 0)
    (hj : j ∈ live P) (eq : direction P j = direction P i) : w.val j ≠ 0 := by
  intro hj'
  have hi' := (live_iff P _).mpr ⟨w,hi⟩
  have ha := (rays_iff P _).mpr ⟨i,hi',rfl⟩
  have na := direction_ne P i
  obtain ⟨C,hc,he⟩ := supported_closed P (H.closed P Q) ha
  obtain ⟨r,rfl⟩ := shape P na hc
  obtain ⟨y,hy,hz⟩ := masked_closed P (H.closed P Q) w i
  obtain ⟨C,hC⟩ := y.property
  have entry (k : P.J) : gammaForm d k.val (ProjectedStationary.sum P P.u C) = y.val k :=
    congrFun hC k
  have seen : Seen P (direction P i) (ProjectedStationary.sum P P.u C) := by
    intro k hk
    rw [entry] at hk
    exact by_contra fun hn => hk (hz _ hn)
  obtain ⟨t,ht⟩ := shape P na seen
  rw [ht] at seen
  simp_rw [ht] at entry
  have nz := (he j).mpr ((cell_iff P _ _).mpr ⟨j,hj,eq,rfl⟩)
  have hn : r ≠ 0 := by
    intro hr'
    apply nz
    rw [hr',vecMulVec_zero,map_zero]
  have ne : t ∉ K ∙ r := by
    intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    have ej := entry j
    rw [vecMulVec_smul,map_smul,smul_eq_mul,hy _ eq,hj'] at ej
    have ez := (mul_eq_zero.mp ej).resolve_right nz
    have ei := entry i
    rw [ez,zero_smul,vecMulVec_zero,map_zero,hy _ rfl] at ei
    exact hi ei.symm
  exact ne (unique_row A H hx hs na hn hc seen)

lemma many (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (H : Weak P Q) : 4 ≤ (rays P).card := by
  have rep (a : rays P) : ∃ j : P.J, j ∈ live P ∧ direction P j = a.val :=
    (rays_iff P _).mp a.property
  choose f hf he using rep
  let M : ↥(values P).range →ₗ[K] (↥(rays P) → K) :=
    LinearMap.pi (fun a => (LinearMap.proj (f a)).comp (values P).range.subtype)
  have inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    refine Subtype.ext (funext fun i => ?_)
    by_contra hi
    have hi' := (live_iff P _).mpr ⟨w,hi⟩
    let a : rays P := ⟨direction P i,(rays_iff P _).mpr ⟨i,hi',rfl⟩⟩
    exact hits A P hx hs H w i (f a) hi (hf a) (he a) (congrFun hw a)
  have le := Submodule.finrank_le M.range
  rw [LinearMap.finrank_range_of_inj inj,LinearMap.finrank_range_of_inj (values_inj P),
    Module.finrank_pi,Fintype.card_coe] at le
  exact H.four.trans le



end
end MatrixAlgebras.R017773.AtomProjection
