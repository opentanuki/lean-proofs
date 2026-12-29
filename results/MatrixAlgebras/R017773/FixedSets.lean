import MatrixAlgebras.R017773.FixedAlternating
namespace MatrixAlgebras.R017773.FixedCase
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.OneWord MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Vec 3 ℂ} {i j : Fin 21}


namespace Frame
variable {P : Setup d v} (R : Frame P)


def I (d : SquareAlgorithm ℂ 21) (v : Col) : Finset Idx := by
  classical
  exact univ.filter (Low d v)

def J : Finset Idx := by
  classical
  exact univ.filter (fun i => i ∉ I d v ∧ point d R.k i ≠ 0)

@[simp] lemma memI : i ∈ I d v ↔ Low d v i := by
  classical
  simp [I]
@[simp] lemma memJ : i ∈ R.J ↔ i ∉ I d v ∧ point d R.k i ≠ 0 := by
  classical
  simp [J]

lemma small (P : Setup d v) : (I d v).card < 15 :=
  P.few _ fun i hi => ThreeActive.low_of_fixed P.F.R i (memI.mp hi)

lemma covered (P : Setup d v) : E d v ≤ full d v (I d v) := by
  rw [← P.F.tests]
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hc,a,rfl⟩
  exact conductor P.F.R.generic.1 P.F.R.nonzero hc
    (fun i hi => memI.mpr (P.fixed i (P.F.all C hc hi))) a

lemma exceptional : R.J.card ≤ 2 := by
  apply (Narrow.every (cycle d)).2.1 R.k R.nk R.J
  intro i hi z
  obtain ⟨h,n⟩ := R.memJ.mp hi
  obtain ⟨c,r,s,hc⟩ := R.high (fun e => h (memI.mpr e))
  have eq := (smul_eq_zero.mp hc).resolve_right n
  have vanish (u : Col) (hu : (u ᵥ* V d i) ᵥ* P.Q.A = 0) : u ⬝ᵥ (V d i *ᵥ z) = 0 := by
    have zero : u ᵥ* V d i = 0 := (bijective P.Q.inv).1 (hu.trans (map_zero P.Q.A.vecMulLinear).symm)
    rw [dotProduct_mulVec,zero,zero_dotProduct]
  have fz := vanish R.f (r.trans (by rw [eq,zero_smul]))
  have gz := vanish R.g (s.trans (by rw [eq,zero_smul,neg_zero]))
  apply Extras.vector_in_line R.nk
  intro u hu
  obtain ⟨a,b,eu⟩ := R.repr hu
  rw [cycle_U,eu,add_dotProduct,smul_dotProduct,smul_dotProduct,fz,gz,smul_zero,smul_zero,zero_add]

def read : Mat ℂ →ₗ[ℂ] (↥R.J → ℂ) := LinearMap.pi (fun i => External.gammaForm d i.val)

lemma seven : 7 ≤ Module.finrank ℂ R.read.ker := by
  have h := R.read.finrank_range_add_finrank_ker
  have u := R.read.range.finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at u
  rw [show Module.finrank ℂ (Mat ℂ) = 9 by simp [Mat,Module.finrank_matrix]] at h
  have := R.exceptional
  omega

lemma projection (T : ↥R.read.ker) :
    (fun b => R.k b • T.val) ∈ H d v (I d v) := by
  classical
  have ex (i : Idx) : ∃ t : ℂ, (i ∉ I d v → t = 0) ∧
      ∀ a, point d v i a * t = point d R.k i a * gamma d i T.val := by
    by_cases hi : i ∈ I d v
    · obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp ((memI.mp hi) R.k)
      refine ⟨t * gamma d i T.val,fun h => (h hi).elim,fun a => ?_⟩
      rw [← ht,Pi.smul_apply,smul_eq_mul]
      ring
    refine ⟨0,fun _ => rfl,fun a => ?_⟩
    by_cases n : point d R.k i = 0
    · rw [n,Pi.zero_apply,zero_mul,mul_zero]
    have zero : gamma d i T.val = 0 := congrFun (LinearMap.mem_ker.mp T.property)
      ⟨i,R.memJ.mpr ⟨hi,n⟩⟩
    rw [zero,mul_zero,mul_zero]
  choose t ht he using ex
  apply criterion t ht
  intro b a e
  change _ = R.k b * T.val a e
  rw [← projected_identity d]
  exact sum_congr rfl fun i _ => by rw [mul_right_comm,he,mul_right_comm]; rfl

end Frame
end
end MatrixAlgebras.R017773.FixedCase

