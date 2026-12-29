import MatrixAlgebras.R017773.ThreeActive
namespace MatrixAlgebras.R017773.ThreeActive
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} {i j : Fin 21}

namespace Stage
variable (P : Stage d v)

lemma represent (hi : i ∈ P.G) (hj : j ∈ P.G)
    (dist : point d v j ∉ ℂ ∙ point d v i)
    {B : Triple ℂ} (hB : B ∈ D d v) (nB : B ≠ 0)
    (bi : i ∉ support d B) (bj : j ∉ support d B)
    {T : Mat ℂ} (ht : T ∈ E d v) (ti : gamma d i T = 0) (tj : gamma d j T = 0) :
    ∃ u, combine (C := B) u = T := by
  let L := read d v i j
  have rank : Module.finrank ℂ L.ker = 3 := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (P.read_surj hi hj dist),finrank_top,
      Module.finrank_prod,Module.finrank_self,P.five] at h
    omega
  let F := (combine (C := B)).codRestrict (E d v)
    (combine_mem P.R.generic.1 P.R.nonzero hB (subset_univ _))
  have img (u) : F u ∈ L.ker := by
    rw [LinearMap.mem_ker]
    exact Prod.ext ((Near.eval_zero d v P.R.nonzero hB u i).mpr fun h => (bi h).elim)
      ((Near.eval_zero d v P.R.nonzero hB u j).mpr fun h => (bj h).elim)
  let G := F.codRestrict L.ker img
  have inj : Function.Injective G := by
    intro x y e
    apply sub_eq_zero.mp
    let u := x - y
    have hu : G u = 0 := by rw [show u = x - y from rfl,map_sub,e,sub_self]
    change u = 0
    have z : combine (C := B) u = 0 := congrArg (fun y : ↥L.ker => y.val.val) hu
    by_contra nu
    apply P.np _ hB nB
    refine ⟨u,nu,fun k hk => ?_⟩
    apply (combine_eval P.R.nonzero hB u k hk).mp
    simp [z,gamma]
  have size : Module.finrank ℂ (Vec 3 ℂ) = Module.finrank ℂ L.ker := by rw [rank]; simp [Vec]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := ℂ) (V := Vec 3 ℂ) (V₂ := ↥L.ker) size (f := G)).mp inj
  obtain ⟨u,hu⟩ := surj ⟨⟨_,ht⟩,LinearMap.mem_ker.mpr (Prod.ext ti tj)⟩
  exact ⟨u,congrArg (fun y : ↥L.ker => y.val.val) hu⟩

lemma split (hi : i ∈ P.G) (hj : j ∈ P.G)
    (dist : point d v j ∉ ℂ ∙ point d v i) :
    ∃ C ∈ D d v, i ∈ support d C ∧ j ∉ support d C := by
  obtain ⟨B,hB,nB,bi,bj⟩ := P.pick_two i j
  obtain ⟨k,hk⟩ : (support d B).Nonempty := by
    by_contra h
    exact P.np _ hB nB ⟨v,P.R.generic.1,fun k hk => (h ⟨k,hk⟩).elim⟩
  obtain ⟨a,ha⟩ := (mem_support d B k).mp hk
  obtain ⟨C,hC,nC,cj,ck⟩ := P.pick_two j k
  refine ⟨C,hC,?_,cj⟩
  by_contra ci
  obtain ⟨u,hu⟩ := P.represent hi hj dist hC nC ci cj
    (conductor P.R.generic.1 P.R.nonzero hB (subset_univ _) a)
    (on_support d B a i bi) (on_support d B a j bj)
  apply ha
  rw [← hu]
  exact (Near.eval_zero d v P.R.nonzero hC u k).mpr (fun h => (ck h).elim)

end Stage
end
end MatrixAlgebras.R017773.ThreeActive

