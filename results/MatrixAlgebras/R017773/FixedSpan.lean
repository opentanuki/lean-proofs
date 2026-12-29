import MatrixAlgebras.R017773.RowSeparation

/-! A deficient projected span fixes its plane across all separated
samples. The argument uses only maximal genericity of the first sample. -/
namespace MatrixAlgebras.R017773.Line.Setup
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)
theorem many_tests (gen : P.Strong) {l : Vec 3 K} (hl : l ≠ 0)
    (hz : ∀ i ∈ on d s, l ⬝ᵥ point d P.v i = 0) :
    12 ≤ (off d s).card + Module.finrank K (E d s) := by
  have sub : (P.weighted l).range ≤ (test d s).range.dualAnnihilator := by
    rintro _ ⟨B,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨C,rfl⟩
    let w := fun i => (l ⬝ᵥ point d P.v i) * betaForm d i B.val * gammaForm d i C
    change (∑ i : off d s, w i.val) = 0
    have sub : off d s ⊆ P.J := by
      rw [P.retained_eq]
      exact fun i hi => ((off_iff _).mp hi).1
    rw [sum_coe_sort (off d s) w,sum_subset sub (fun i hi hn => ?_)]
    · unfold w
      rw [P.dot_eval,show B.val *ᵥ P.v = 0 from B.property,mulVec_zero,dotProduct_zero]
    unfold w
    rw [hz i (mem_sdiff.mpr ⟨by rwa [← P.retained_eq],hn⟩),zero_mul,zero_mul]
  have h := (P.weighted_large gen hl hz).trans (Submodule.finrank_mono sub)
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (test d s).range
  have ht := (test d s).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at he
  rw [show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at ht
  unfold E
  omega



end
end MatrixAlgebras.R017773.Line.Setup

namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
open Filter Topology
variable {s : Vec 3 K} (P Q : Setup d s)

lemma col_zero {l : Vec 3 K} (hp : ∀ i ∈ on d s, l ⬝ᵥ point d P.v i = 0)
    (C : ↥(Line.E d s)) : l ᵥ* C.val = 0 := by
  obtain ⟨u,hu⟩ := Joint.normalize P.nv
  funext j
  have h := P.active_eval l (vecMulVec (Pi.single j 1) u) C
  rw [sum_eq_zero (fun i hi => by rw [hp i hi,zero_mul,zero_mul]),Frame.outer_mulVec,
    hu,one_smul,dotProduct_mulVec,dotProduct_single_one] at h
  exact h.symm

lemma fixed_plane (gen : P.Strong) {l k : Vec 3 K} (hl : l ≠ 0) (_hk : k ≠ 0)
    (hp : ∀ i ∈ on d s, l ⬝ᵥ point d P.v i = 0)
    (hq : ∀ i ∈ on d s, k ⬝ᵥ point d Q.v i = 0) : k ∈ K ∙ l := by
  by_contra hn
  obtain ⟨w,hw,wl,wk⟩ := common_kernel (row l) (row k)
  rw [Placement.row_apply,dotProduct_comm] at wl wk
  obtain ⟨v,hv⟩ := Joint.normalize hw
  let F := (rowTest v).comp (Line.E d s).subtype
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro C hc
    apply Subtype.ext
    ext i j
    have h : (Pi.single i (1 : K)) ᵥ* C.val = 0 := by
      obtain ⟨a,b,c,e⟩ := Internal.basis (u := v) (by rw [dotProduct_comm,hv]; exact one_ne_zero)
        wl wk hl hn (Pi.single i 1)
      rw [e,add_vecMul,add_vecMul,smul_vecMul,smul_vecMul,smul_vecMul,
        show v ᵥ* C.val = 0 from hc,col_zero P hp C,col_zero Q hq C,smul_zero,smul_zero,
        smul_zero,add_zero,add_zero]
    simpa using congrFun h j
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  have m := P.many_tests gen hl hp
  have n := off_size le_rfl d P.ns
  omega

end
end MatrixAlgebras.R017773.RayDimension

