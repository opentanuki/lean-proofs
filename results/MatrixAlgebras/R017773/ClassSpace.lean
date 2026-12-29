import MatrixAlgebras.R017773.ClassCode

/-! Relations in each row class come from testing the projected
first matrices against a row and a vector in the source plane. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s) (x u : Vec 3 K)

abbrev Source (s : Vec 3 K) := ↥(row s).ker

def rel (z : Source s) : Module.Dual K (Space P x) where
  toFun w := ∑ i : classLabels P x,
    (u ⬝ᵥ point d z.val i.val) * beta d (vecMulVec x s) i.val * w i
  map_add' w v := by simp [mul_add,sum_add_distrib]
  map_smul' t v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def relations : Source s →ₗ[K] Module.Dual K (Space P x) where
  toFun := rel P x u
  map_add' z w := by
    apply LinearMap.ext
    intro c
    simp only [rel,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_add,point,mulVec_add,
      dotProduct_add,add_mul,sum_add_distrib,LinearMap.add_apply]
  map_smul' t z := by
    apply LinearMap.ext
    intro c
    simp only [rel,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_smul,point,mulVec_smul,
      dotProduct_smul,smul_eq_mul,mul_assoc,mul_sum,LinearMap.smul_apply,RingHom.id_apply]

lemma relation_mem (z : Source s) :
    relations P x u z ∈ (classCode P x).range.dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨C,rfl⟩
  let f := fun i => (u ⬝ᵥ point d z.val i) * beta d (vecMulVec x s) i * gammaForm d i C
  change ∑ i : classLabels P x, f i.val = 0
  rw [sum_coe_sort _ f,sum_subset (class_sub x) (fun i hi hn => ?_),← sum_coe_sort P.J f]
  · have h := cancel P x u _ z.property C
    simp_rw [P.row_apply] at h
    exact h
  have hh : beta d (vecMulVec x s) i = 0 := by
    have he := not_ne_iff.mp (mt (class_iff _ (⟨i,hi⟩ : P.J)).mpr hn)
    rw [P.row_apply] at he
    exact he
  simp [f,hh]

def joined (v : Vec 3 K) :
    Source s × Source s →ₗ[K] Module.Dual K (Space P x) :=
  ((relations P x u).comp (LinearMap.fst _ _ _)) +
    ((relations P x v).comp (LinearMap.snd _ _ _))

lemma joined_le (v : Vec 3 K) :
    (joined P x u v).range ≤ (classCode P x).range.dualAnnihilator := by
  rintro _ ⟨z,rfl⟩
  exact Submodule.add_mem _ (relation_mem _ _ _ _) (relation_mem _ _ _ _)

lemma read_rel (z : Source s) (i : classLabels P x) :
    relations P x u z (Pi.single i 1) =
      (u ⬝ᵥ point d z.val i.val) * beta d (vecMulVec x s) i.val := by
  simp [relations,rel,Pi.single_apply]

lemma joined_zero (v : Vec 3 K) (z : Source s × Source s) (hz : joined P x u v z = 0)
    (i : Fin 21) (hi : i ∈ classLabels P x) :
    u ⬝ᵥ point d z.1.val i + v ⬝ᵥ point d z.2.val i = 0 := by
  let j : classLabels P x := ⟨i,hi⟩
  have h : relations P x u z.1 (Pi.single j 1) + relations P x v z.2 (Pi.single j 1) = 0 :=
    congrArg (fun f : Module.Dual K (Space P x) => f (Pi.single j 1)) hz
  rw [read_rel,read_rel,← add_mul] at h
  have hn := (class_iff x (⟨i,class_sub _ hi⟩ : P.J)).mp hi
  rw [P.row_apply] at hn
  exact (mul_eq_zero.mp h).resolve_right hn

lemma cost_le (v : Vec 3 K)
    (inj : Function.Injective (joined P x u v)) :
    4 + Module.finrank K (classCode P x).range ≤ (classLabels P x).card := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (classCode P x).range
  rw [show Module.finrank K (Space P x) = (classLabels P x).card by simp [Space]] at he
  have le := Submodule.finrank_mono (joined_le P x u v)
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod] at le
  have hs := LinearMap.finrank_range_add_finrank_ker (row s)
  have hr := Submodule.finrank_le (row s).range
  rw [Module.finrank_self] at hr
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at hs
  unfold Source at le
  omega

end
end MatrixAlgebras.R017773.RayDimension
