import MatrixAlgebras.R017773.FixedFrame
namespace MatrixAlgebras.R017773.FixedCase
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.OneWord MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Vec 3 ℂ} {i j : Fin 21}


namespace Frame
variable {P : Setup d v} (R : Frame P)


lemma proportional (i : Idx) (a w : Col) :
    (a ⬝ᵥ point d w i) • R.proj i w = (a ⬝ᵥ R.proj i w) • point d w i := by
  by_contra ne
  have c : Continuous (R.proj i) := (R.proj i).continuous_of_finiteDimensional
  have p : Continuous (fun x => point d x i) := (U d i).mulVecLin.continuous_of_finiteDimensional
  have op : IsOpen {x | (a ⬝ᵥ point d x i) • R.proj i x ≠ (a ⬝ᵥ R.proj i x) • point d x i} := by
    have row : Continuous (Placement.row a) := (Placement.row a).continuous_of_finiteDimensional
    exact isOpen_ne_fun ((row.comp p).smul c) ((row.comp c).smul p)
  obtain ⟨z,hz,hw⟩ := Flags.choose_open d _ op ⟨w,ne⟩
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (R.proj_generic i hw.self_of_nhds)
  exact hz (by rw [← hb,dotProduct_smul,smul_eq_mul,smul_smul,mul_comm])

lemma diff (i : Idx) (a : Col) (ha : a ⬝ᵥ point d v i = 1) (w : Col) :
    R.proj i w - (a ⬝ᵥ R.proj i v) • point d w i ∈ ℂ ∙ point d v i := by
  have h := R.proportional i a (v + w)
  have ev := R.proportional i a v
  rw [ha,one_smul] at ev
  have eq : point d (v + w) i = point d v i + point d w i := mulVec_add _ _ _
  rw [map_add,eq,dotProduct_add,dotProduct_add,ha,add_smul,one_smul,smul_add,
    R.proportional i a w,add_smul,smul_add,smul_add] at h
  refine Submodule.mem_span_singleton.mpr
    ⟨(a ⬝ᵥ R.proj i w) - (a ⬝ᵥ point d w i) * (a ⬝ᵥ R.proj i v),?_⟩
  rw [sub_smul,mul_smul,← ev]
  rw [← ev] at h
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr h.symm using 1
  abel

def Low (d : SquareAlgorithm ℂ 21) (v : Col) (i : Idx) : Prop :=
  ∀ z, point d z i ∈ ℂ ∙ point d v i

lemma low (hi : Low d v i) :
    R.r i ∈ ℂ ∙ point d v i ∧ R.s i ∈ ℂ ∙ point d v i := by
  obtain ⟨a,ha⟩ := normalize (P.F.R.nonzero i)
  have mem (z) : R.proj i z ∈ ℂ ∙ point d v i :=
    by
      simpa using (ℂ ∙ point d v i).add_mem (R.diff i a ha z)
        ((ℂ ∙ point d v i).smul_mem (a ⬝ᵥ R.proj i v) (hi z))
  exact ⟨by simpa [proj,R.gy,R.fy] using mem R.y,
    by simpa [proj,R.fx,R.gx] using mem R.x⟩



lemma high (hi : ¬ Low d v i) :
    ∃ c : ℂ, R.r i = c • point d R.y i ∧ R.s i = -(c • point d R.x i) ∧
      c • point d R.k i = 0 := by
  obtain ⟨a,ha⟩ := normalize (P.F.R.nonzero i)
  let c := a ⬝ᵥ R.proj i v
  have aux (z) (hz : point d z i ∉ ℂ ∙ point d v i) : R.proj i z = c • point d z i := by
    have nz : point d z i ≠ 0 := fun h => hz (by rw [h]; exact Submodule.zero_mem _)
    obtain ⟨b,hb⟩ := normalize nz
    have h := R.proportional i b z
    rw [hb,one_smul] at h
    have l : R.proj i z - c • point d z i ∈ ℂ ∙ point d v i := R.diff i a ha z
    rw [h,← sub_smul] at l
    have e : b ⬝ᵥ R.proj i z - c = 0 := by_contra fun ne => hz (((ℂ ∙ point d v i).smul_mem_iff ne).mp l)
    exact h.trans (by rw [sub_eq_zero.mp e])
  have eq (z) : R.proj i z = c • point d z i := by
    by_cases h : point d z i ∈ ℂ ∙ point d v i
    swap
    · exact aux z h
    obtain ⟨w,hw⟩ := not_forall.mp hi
    have hz : point d (w + z) i ∉ ℂ ∙ point d v i := by
      intro e
      apply hw
      simpa only [point,mulVec_add,add_sub_cancel_right] using (ℂ ∙ point d v i).sub_mem e h
    have e := aux (w + z) hz
    rw [map_add,aux w hw,show point d (w + z) i = point d w i + point d z i from
      mulVec_add _ _ _,smul_add] at e
    exact add_left_cancel e
  refine ⟨c,?_,?_,?_⟩
  · simpa [proj,R.gy,R.fy] using eq R.y
  · simpa [proj,R.fx,R.gx] using congrArg Neg.neg (eq R.x)
  · simpa [proj,dotProduct_comm R.f R.k,dotProduct_comm R.g R.k,R.kf,R.kg] using (eq R.k).symm

end Frame
end
end MatrixAlgebras.R017773.FixedCase

