import MatrixAlgebras.R017773.FlagSystem
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.SecondRelation

def A (R : Relation d v) : (Vec 3 K × Vec 3 K) →ₗ[K] (↥(Z d v) → Vec 3 K) where
  toFun p B := X d v p.1 B R.z + X d v p.2 B R.w
  map_add' p q := by
    funext B
    simp only [← Left.applied,Pi.add_apply,Prod.fst_add,Prod.snd_add,mulVec_add]
    abel
  map_smul' c p := by
    funext B
    simp only [← Left.applied,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,mulVec_smul,
      smul_add,RingHom.id_apply]

lemma five (R : Relation d v) : Module.finrank K (A R).range ≤ 5 := by
  have ne : (A R).ker ≠ ⊥ := by
    intro h
    have mem : (R.x,R.y) ∈ (A R).ker := LinearMap.mem_ker.mpr (funext R.eq)
    rw [h] at mem
    exact R.nx (congrArg Prod.fst (show (R.x,R.y) = 0 from mem))
  have n : Module.finrank K (A R).ker ≠ 0 := fun h => ne (Submodule.finrank_eq_zero.mp h)
  have eq := (A R).finrank_range_add_finrank_ker
  rw [show Module.finrank K (Vec 3 K × Vec 3 K) = 6 by simp [Vec,Module.finrank_prod]] at eq
  omega

lemma equation_all (T : Triple K) (e : Fin 3) (B : ↥(Z d v)) (j : Fin 3) :
    (∑ a, (B.val.1 a).val *ᵥ T a e) j =
      ∑ i, system d v T i * (B.val.2 i * W d i j e) := by
  let C := vecMulVec (Pi.single e (1 : K)) (Pi.single j 1)
  have key (a k : Fin 3) :
      ∑ i, point d v i a * (U d i *ᵥ T a k) k * (B.val.2 i * W d i j e) =
        if k = e then ((B.val.1 a).val *ᵥ T a k) j else 0 := by
    have h := Internal.pair (d := d) (I := univ) (C := C) (fun _ hi => (hi (mem_univ _)).elim)
      (Pi.single k 1) (T a k) (B.val.1 a).val
    simp only [External.b,single_dotProduct,one_mul,C,Frame.outer_mulVec,Pi.smul_apply,
      smul_eq_mul,Pi.single_apply,mul_ite,mul_zero,mul_one] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i _
    rw [(second_iff d v _).mp B.property i a]
    simp [gamma,vecMulVec_apply,Pi.single_apply,mul_ite]
    ring
  calc
    _ = ∑ a, ∑ k, ∑ i, point d v i a * (U d i *ᵥ T a k) k *
        (B.val.2 i * W d i j e) := by simp_rw [key]; simp [Finset.sum_apply]
    _ = _ := by
      simp only [system,LinearMap.coe_mk,AddHom.coe_mk,sum_mul]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

section
variable {F : Type*} [NontriviallyNormedField F] {d : SquareAlgorithm F 21} {v : Vec 3 F}

lemma column (D : Direction d v) (R : Relation d v) (sur : Function.Surjective (system d v))
    (i : Fin 21) (e : Fin 3) :
    (fun B : ↥(Z d v) => B.val.2 i • (W d i).col e) ∈ (A R).range := by
  obtain ⟨T,ht⟩ := sur (Pi.single i 1)
  obtain ⟨x,y,h,_⟩ := split D R (fun a => T a e)
  refine ⟨(x,y),?_⟩
  funext B
  change X d v x B R.z + X d v y B R.w = _
  rw [h]
  funext j
  rw [equation_all,ht]
  simp [Pi.single_apply]

end
end
end MatrixAlgebras.R017773.Flags
