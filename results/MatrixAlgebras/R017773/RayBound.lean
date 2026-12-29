import MatrixAlgebras.R017773.RayDimension

/-! The first conductor injects into the space of scalar functions on
its active directions when each active group has at most four labels. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
noncomputable section
variable {K : Type*} [Field K] [Infinite K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y)

lemma here (hx : X ∈ parts d 1) {a r : Vec 3 K}
    (h : ∀ i : P.J, gammaForm d i.val (vecMulVec a r) ≠ 0 → i.val ∈ cell P a) :
    Here d X (cell P a) a r := by
  intro i hi
  by_cases ix : i ∈ X
  · exact Or.inr ix
  exact Or.inl (h ⟨i,by rw [ProjectedWitness.complement A P hx]; exact mem_compl.mpr ix⟩ hi)

def Capacity : Prop := ∀ a ∈ rays P, (cell P a).card ≤ 4

lemma same (hx : X ∈ parts d 1) (hs : IsSupport d B X) (full : Full P) (cap : Capacity A P)
    (w : ↥(values P).range) (i j : P.J) (hi : w.val i ≠ 0)
    (hj : j ∈ live P) (eq : direction P j = direction P i) : w.val j ≠ 0 := by
  intro hj'
  have hi' := (live_iff P _).mpr ⟨w,hi⟩
  have ha := (rays_iff P _).mpr ⟨i,hi',rfl⟩
  have na := direction_ne P i
  obtain ⟨C,hc,he⟩ := supported P full ha
  obtain ⟨r,rfl⟩ := shape P na hc
  have hr := here A P hx (fun i => (he i).mp)
  obtain ⟨y,hy,hz⟩ := masked P full w i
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
  have here' : Here d X (cell P (direction P i)) (direction P i) t := by
    apply here A P hx
    intro k hk
    have he' := seen k hk
    rw [entry] at hk
    exact (cell_iff P _ _).mpr ⟨k,(live_iff P _).mpr ⟨y,hk⟩,he',rfl⟩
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
  have big := large A r t hs (norm P i) hr here' hn ne
  exact absurd big (not_le_of_gt (Nat.lt_succ_of_le (cap _ ha)))

lemma directions (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (full : Full P) (cap : Capacity A P) : 5 ≤ (rays P).card := by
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
    exact same A P hx hs full cap w i (f a) hi (hf a) (he a) (congrFun hw a)
  have le := Submodule.finrank_le M.range
  rw [LinearMap.finrank_range_of_inj inj,LinearMap.finrank_range_of_inj (values_inj P),
    Module.finrank_pi,Fintype.card_coe] at le
  exact full.five.trans le

lemma capacity (hx : X ∈ parts d 1) (full : Full P)
    (cap : Shortening.ProjectedCapacity A) : Capacity A P := by
  intro a ha
  obtain ⟨C,hc,he⟩ := supported P full ha
  have na : a ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := (rays_iff P _).mp ha
    exact direction_ne P i
  obtain ⟨t,rfl⟩ := shape P na hc
  have sub : cell P a ⊆ P.J := by
    intro i hi
    obtain ⟨j,_,_,rfl⟩ := (cell_iff P _ _).mp hi
    exact j.property
  apply cap a na _ (by rwa [← ProjectedWitness.complement A P hx])
  exact fun i hi => fixed P full na hc ⟨i,sub hi⟩ ((he ⟨i,sub hi⟩).mpr hi)

end
end MatrixAlgebras.R017773.RayDimension
