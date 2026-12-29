import MatrixAlgebras.R017773.ClassPlane

/-! If at most eight projected labels lie outside a plane, choose
a nonzero vector in the source plane on which all the projected
output relations vanish. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s) (l : Vec 3 K)

def relation (z : Vec 3 K) (C : Mat K) :
    Module.Dual K (↥(outer P Q l) → K) where
  toFun w := ∑ i : outer P Q l, (l ⬝ᵥ point d z i.val) * w i * gamma d i.val C
  map_add' x y := by simp [mul_add,add_mul,sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma relation_apply (z : Vec 3 K) (C : Mat K) (i : outer P Q l) :
    relation P Q l z C (Pi.single i 1) = (l ⬝ᵥ point d z i.val) * gamma d i.val C := by
  simp [relation,Pi.single_apply]

lemma annihilate (hn : Q.v ∉ K ∙ P.v) {z : Vec 3 K} (hz : s ⬝ᵥ z = 0)
    {C : Mat K} (hc : l ᵥ* C = 0) :
    relation P Q l z C ∈ (observed P Q l).range.dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨B,rfl⟩
  exact (outer_pair P Q l hn hz B C).trans (by rw [dotProduct_mulVec,hc,zero_dotProduct])

private lemma singleton {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (L : Submodule K M) (le : Module.finrank K L ≤ 1) : ∃ v : L, ∀ w : L, ∃ c : K, c • v = w :=
  finrank_le_one_iff.mp le

lemma plane_vector (hn : Q.v ∉ K ∙ P.v)
    (big : 7 ≤ Module.finrank K (observed P Q l).range)
    (small : (outer P Q l).card ≤ 8) :
    ∃ z : Vec 3 K, z ≠ 0 ∧ s ⬝ᵥ z = 0 ∧ ∀ C : Mat K, l ᵥ* C = 0 →
      ∀ i : outer P Q l, (l ⬝ᵥ point d z i.val) * gamma d i.val C = 0 := by
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq (observed P Q l).range
  rw [Module.finrank_pi,Fintype.card_coe] at eq
  have le : Module.finrank K (observed P Q l).range.dualAnnihilator ≤ 1 := by omega
  obtain ⟨w,hw⟩ := singleton (observed P Q l).range.dualAnnihilator le
  have val (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (C : Mat K) (hc : l ᵥ* C = 0) :
      ∃ c : K, ∀ i : outer P Q l, c * w.val (Pi.single i 1) =
        (l ⬝ᵥ point d z i.val) * gamma d i.val C := by
    obtain ⟨c,he⟩ := hw ⟨_,annihilate P Q l hn hz hc⟩
    refine ⟨c,fun i => ?_⟩
    rw [← relation_apply]
    exact congrArg (fun f : ↥(observed P Q l).range.dualAnnihilator =>
      f.val (Pi.single i 1)) he
  by_cases pivot : ∃ i : outer P Q l, w.val (Pi.single i 1) ≠ 0
  · obtain ⟨i,hi⟩ := pivot
    obtain ⟨z,hz,hs,hb⟩ := common_kernel (row s) (row (l ᵥ* U d i.val))
    rw [Placement.row_apply,← dotProduct_mulVec] at hb
    refine ⟨z,hz,hs,fun C hc j => ?_⟩
    obtain ⟨c,he⟩ := val z hs C hc
    have h := he i
    rw [point,hb,zero_mul] at h
    rw [← he,(mul_eq_zero.mp h).resolve_right hi,zero_mul]
  push Not at pivot
  refine ⟨P.v,P.nv,P.sv,fun C hc j => ?_⟩
  obtain ⟨c,he⟩ := val _ P.sv C hc
  rw [← he,pivot,mul_zero]

end
end MatrixAlgebras.R017773.RayDimension
