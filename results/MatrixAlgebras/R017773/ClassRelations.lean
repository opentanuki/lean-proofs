import MatrixAlgebras.R017773.ClassTriple

/-! A planar class of six or more labels supports a nonzero output
test after discarding the three original atom labels. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s) (l : Vec 3 K)

lemma outer_generic : ∃ z, s ⬝ᵥ z = 0 ∧ ∀ i ∈ outer P Q l, l ⬝ᵥ point d z i ≠ 0 := by
  obtain ⟨t,ht⟩ := (avoid_near P Q l).exists
  refine ⟨path P Q t,by rw [path,dotProduct_add,dotProduct_smul,P.sv,Q.sv,smul_zero,add_zero],?_⟩
  intro i hi he
  obtain ⟨hj,out⟩ := mem_sdiff.mp hi
  let j : P.J := ⟨i,hj⟩
  have hz : l ⬝ᵥ point d Q.v i = 0 := ht j he
  rw [eq_path,dotProduct_add,dotProduct_smul,hz,smul_zero,add_zero] at he
  exact out ((in_iff j).mpr ⟨he,hz⟩)

def gate (d : SquareAlgorithm K 21) (l z : Vec 3 K) (O : Support 21) :
    Mat K →ₗ[K] (↥O → K) :=
  LinearMap.pi fun i => (l ⬝ᵥ point d z i.val) • betaForm d i.val

def check (d : SquareAlgorithm K 21) (O : Support 21) :
    Mat K →ₗ[K] Module.Dual K (↥O → K) where
  toFun C :=
    {toFun := fun w => ∑ i : O, w i * gammaForm d i.val C
     map_add' := by intros; simp [add_mul,sum_add_distrib]
     map_smul' := by intros; simp [mul_assoc,mul_sum]}
  map_add' C D := by
    apply LinearMap.ext
    intro w
    simp [mul_add,sum_add_distrib]
  map_smul' c C := by
    apply LinearMap.ext
    intro w
    change (∑ i : O, w i * gammaForm d i.val (c • C)) = c * ∑ i : O, w i * gammaForm d i.val C
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul]; ring

variable {O : Support 21} {z : Vec 3 K}

lemma gate_lower (sub : outer P Q l ⊆ O)
    (hn : ∀ i ∈ outer P Q l, l ⬝ᵥ point d z i ≠ 0) :
    Module.finrank K (observed P Q l).range ≤ Module.finrank K (gate d l z O).range := by
  have le : (gate d l z O).ker ≤ (observed P Q l).ker := by
    intro B hb
    apply LinearMap.mem_ker.mpr
    funext i
    have h : (l ⬝ᵥ point d z i.val) * betaForm d i.val B = 0 :=
      congrFun (LinearMap.mem_ker.mp hb) ⟨i.val,sub i.property⟩
    exact (mul_eq_zero.mp h).resolve_left (hn _ i.property)
  have h := Submodule.finrank_mono le
  have g := (gate d l z O).finrank_range_add_finrank_ker
  have t := (observed P Q l).finrank_range_add_finrank_ker
  omega

def rowTest (l : Vec 3 K) : Mat K →ₗ[K] Vec 3 K where
  toFun C := l ᵥ* C
  map_add' := fun x y => vecMul_add x y l
  map_smul' := fun _ _ => vecMul_smul _ _ _

lemma gate_check (hn : Q.v ∉ K ∙ P.v) (hz : s ⬝ᵥ z = 0)
    (sub : outer P Q l ⊆ O) :
    ((check d O).comp (rowTest l).ker.subtype).range ≤ (gate d l z O).range.dualAnnihilator := by
  rintro _ ⟨C,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨B,rfl⟩
  let f := fun i => (l ⬝ᵥ point d z i) * beta d B i * gamma d i C.val
  change ∑ i : O, f i.val = 0
  rw [sum_coe_sort O f,← sum_subset sub (fun i _ hi => ?_),
    ← sum_coe_sort (outer P Q l) f]
  · exact (outer_pair P Q l hn hz B C.val).trans (by
      rw [dotProduct_mulVec,show l ᵥ* C.val = 0 from C.property,zero_dotProduct])
  simp only [f,off P Q l hn hi hz,zero_mul]

lemma class_test (hn : Q.v ∉ K ∙ P.v) (sub : outer P Q l ⊆ O)
    (big : 7 ≤ Module.finrank K (observed P Q l).range) (small : O.card ≤ 12) :
    ∃ C : Mat K, C ≠ 0 ∧ l ᵥ* C = 0 ∧ ∀ i ∈ O, gamma d i C = 0 := by
  obtain ⟨z,hz,ho⟩ := outer_generic P Q l
  let F := (check d O).comp (rowTest l).ker.subtype
  have le := Submodule.finrank_mono (gate_check P Q l hn hz sub)
  have gt := big.trans (gate_lower P Q l sub ho)
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (gate d l z O).range
  rw [Module.finrank_pi,Fintype.card_coe] at he
  have hk : F.ker ≠ ⊥ := by
    intro eq
    have hr := Submodule.finrank_le (rowTest l).range
    have hd := (rowTest l).finrank_range_add_finrank_ker
    rw [show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at hd
    rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at hr
    have hf := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp eq)
    change Module.finrank K F.range ≤ _ at le
    omega
  obtain ⟨C,hc,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨C.val,fun h => nc (Subtype.ext h),C.property,fun i hi => ?_⟩
  have h := congrArg (fun f : Module.Dual K (↥O → K) => f (Pi.single (⟨i,hi⟩ : O) 1))
    (LinearMap.mem_ker.mp hc)
  change (∑ j : O, (Pi.single (⟨i,hi⟩ : O) 1 : ↥O → K) j * gammaForm d j.val C.val) = 0 at h
  change gammaForm d i C.val = 0
  simpa [Pi.single_apply] using h

end
end MatrixAlgebras.R017773.RayDimension
