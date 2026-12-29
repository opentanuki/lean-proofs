import MatrixAlgebras.R017773.ActiveRows

/-! Cubic interpolation isolates one fixed cluster while retaining
nonzero values on every moving label. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

open MatrixAlgebras.R017773.External
variable {i j : Fin 21}

lemma separate_still (hi : i ∈ F.still) (hj : j ∈ F.moving) :
    F.param i ≠ F.param j := by
  intro eq
  obtain ⟨ai,fi⟩ := (F.mem_still i).mp hi
  obtain ⟨aj,mj⟩ := (F.mem_moving j).mp hj
  obtain ⟨z,hz⟩ := not_forall.mp mj
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((F.parameter_iff aj ai).mp eq.symm)
  have nt : c ≠ 0 := fun e => F.R.nonzero i (hc.symm.trans (by rw [e,zero_smul]))
  have eq' := PairLines.proportional F.R.stable (F.R.nonzero j) hc hz
  have mem : point d z i ∈ ℂ ∙ point d v j := Submodule.mem_span_singleton_trans
    (fi z) ((F.parameter_iff aj ai).mp eq.symm)
  apply hz
  have y := Submodule.smul_mem _ c⁻¹ mem
  unfold point at y
  rwa [← eq',smul_mulVec,inv_smul_smul₀ nt] at y

def interpTest (r : ℂ) (u : Vec 3 ℂ) : Mat ℂ :=
  combine (C:=F.B) u - r • combine (C:=F.A) u

lemma interp_eval (r : ℂ) (u : Vec 3 ℂ) (i : Fin 21) :
    gamma d i (F.interpTest r u) = (F.param i - r) * F.t i * (u ⬝ᵥ point d v i) := by
  have e : gammaForm d i (combine (C:=F.A) u) = F.t i * (u ⬝ᵥ point d v i) := by
    change gammaForm d i (∑ a, u a • F.A a) = _
    rw [map_sum,dotProduct,mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [map_smul,smul_eq_mul,show gammaForm d i (F.A j) = _ from F.av i j]
      ring
  change gammaForm d i (F.interpTest r u) = _
  rw [interpTest,map_sub,map_smul,smul_eq_mul,e,
    show gammaForm d i (combine (C:=F.B) u) = _ from TwoImage.eval F u i]
  ring

def interpLift (r : ℂ) (u z : Vec 3 ℂ) (i : Fin 21) : ℂ :=
  (F.param i - r) * F.t i * (u ⬝ᵥ point d z i)

lemma interp_lift (r : ℂ) (u z : Vec 3 ℂ) :
    eval d v (F.interpLift r u z) = fun b => z b • F.interpTest r u := by
  have b := (lift_combine F.R.generic.1 F.R.nonzero F.hb
    (t := fun i => F.t i * F.param i) F.bv u z).2
  have a := (lift_combine F.R.generic.1 F.R.nonzero F.ha F.av u z).2
  have e : F.interpLift r u z =
      (fun i => (u ⬝ᵥ point d z i) * (F.t i * F.param i)) -
      r • (fun i => (u ⬝ᵥ point d z i) * F.t i) := by
    funext i
    simp only [interpLift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,map_sub,map_smul,a,b]
  funext i
  simp only [interpTest,Pi.sub_apply,Pi.smul_apply,smul_sub,smul_comm r (z i)]

lemma interp_mem (r : ℂ) (u : Vec 3 ℂ) : F.interpTest r u ∈ E d v := by
  rw [← F.tests]
  exact Submodule.sub_mem _ (combine_test F.hb u) (Submodule.smul_mem _ _ (combine_test F.ha u))

lemma interp_shape (four : (F.still.image F.param).card = 4) (hi : i ∈ F.still) :
    ∃ r u, (∀ j ∈ F.still, gamma d j (F.interpTest r u) ≠ 0 ↔ F.param i = F.param j) ∧
      ∀ j ∈ F.moving, gamma d j (F.interpTest r u) ≠ 0 := by
  classical
  obtain ⟨H⟩ := F.chain
  let I := F.still.image F.param
  have mem : F.param i ∈ I := mem_image_of_mem _ hi
  obtain ⟨r,s,t,_,_,_,e⟩ := card_eq_three.mp
    (show (I.erase (F.param i)).card = 3 by rw [card_erase_of_mem mem,four])
  refine ⟨r,H.quadratic s t,?_⟩

  have key (j) (hj : j ∈ F.G) :
      gamma d j (F.interpTest r (H.quadratic s t)) ≠ 0 ↔
        F.param j ∉ I.erase (F.param i) := by
    rw [F.interp_eval,H.quad s t _ hj,e]
    simp only [mem_insert,mem_singleton,ne_eq,mul_eq_zero,sub_eq_zero,
      (F.mem j).mp hj,H.weight_ne j hj]
    tauto
  constructor
  · intro j hj
    rw [key j ((F.mem_still j).mp hj).1,mem_erase]
    have : F.param j ∈ I := mem_image_of_mem _ hj
    simp [this,eq_comm]
  intro j hj
  apply (key j ((F.mem_moving j).mp hj).1).mpr
  intro hit
  obtain ⟨k,hk,eq⟩ := mem_image.mp (mem_erase.mp hit).2
  exact F.separate_still hk hj eq

lemma interp_support {r : ℂ} {u : Vec 3 ℂ}
    (active : ∀ j ∈ F.still, gamma d j (F.interpTest r u) ≠ 0 ↔ F.param i = F.param j)
    (z : Vec 3 ℂ) (j) (hj : j ∉ F.moving) (no : j ∉ F.cluster i) :
    F.interpLift r u z j = 0 := by
  by_cases a : j ∈ F.G
  · have fixed : Fixed d v j := by_contra fun ne => hj ((F.mem_moving j).mpr ⟨a,ne⟩)
    have still := (F.mem_still j).mpr ⟨a,fixed⟩
    have e : gamma d j (F.interpTest r u) = 0 :=
      by_contra fun n => no ((F.mem_cluster i j).mpr ⟨still,(active j still).mp n⟩)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed z)
    rw [F.interp_eval] at e
    rw [interpLift,← hc,dotProduct_smul,smul_eq_mul,mul_left_comm,e,mul_zero]
  rw [interpLift,not_ne_iff.mp (mt (F.mem j).mpr a),mul_zero,zero_mul]

end Pair

end
end MatrixAlgebras.R017773.CubicCode

