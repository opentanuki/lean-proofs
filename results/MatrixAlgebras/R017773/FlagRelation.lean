import MatrixAlgebras.R017773.FlagSymmetry
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

omit [CharZero K] in
lemma determinant (D : Direction d v) (hs : Stable d v) (Y : Exchange d v)
    (R : Relation d v) {a b : Vec 3 K} (r : Rel d v R.z R.w a b) :
    ∀ i k, R.x i * b k - a i * R.y k + (R.x k * b i - a k * R.y i) = 0 := by
  let M := vecMulVec R.x b - vecMulVec a R.y
  have q (i) (hi : (Y.B Y.j).val.2 i ≠ 0) :
      form M (point d v i) (point d v i) = 0 := by
    have e := congrArg (sample d v i) (minor_zero D Y R r)
    rw [map_sub,second_eval,second_eval,map_zero] at e
    have E := congrArg (fun x => x * point d v i Y.j) e
    change (_ - _) * point d v i Y.j = 0 * point d v i Y.j at E
    rw [sub_mul,zero_mul,mul_right_comm _ _ (point d v i Y.j),Y.coeff,
      mul_right_comm ((Y.word R.y).val.2 i) _ _,Y.coeff] at E
    unfold M form
    rw [sub_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_sub,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm _ R.x,dotProduct_comm _ a]
    apply mul_left_cancel₀ hi
    rw [mul_zero]
    linear_combination E
  exact no_conic d v hs D.nz D.cov _ Y.nonzero M q

omit [CompleteSpace K] in
lemma multiple {x b a y : Vec 3 K} {k : Fin 3} (hx : x k ≠ 0) (ha : a k = 0)
    (det : ∀ i j, x i * b j - a i * y j + (x j * b i - a j * y i) = 0) :
    b = (y k / x k) • a := by
  have bk : b k = 0 := by
    have e := det k k
    rw [ha,zero_mul,sub_zero,← two_mul] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left two_ne_zero)).resolve_left hx
  funext i
  have e := det i k
  rw [ha,bk,zero_mul,mul_zero] at e
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hx]
  linear_combination e


omit [CompleteSpace K] in
lemma right_multiple {x b a y : Vec 3 K} {c : K} (ha : a ≠ 0) (hb : b = c • a)
    (det : ∀ i j, x i * b j - a i * y j + (x j * b i - a j * y i) = 0) :
    y = c • x := by
  obtain ⟨k,hk⟩ := nonzero_coord ha
  subst b
  simp only [Pi.smul_apply,smul_eq_mul] at det
  have eq : y k = c * x k := by
    apply mul_left_cancel₀ hk
    have e := det k k
    rw [← two_mul] at e
    linear_combination -((mul_eq_zero.mp e).resolve_left two_ne_zero)
  funext j
  rw [Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ hk
  have e := det k j
  rw [eq] at e
  linear_combination -e

omit [CompleteSpace K] [CharZero K] in
lemma killed {a : Vec 3 K} {t : K} (R : Relation d v)
    (h : Rel d v R.z R.w a (t • a)) : Kills d v (R.z + t • R.w) a := by
  intro B
  have e := h B
  rw [← Left.applied,← Left.applied,mulVec_smul,Left.applied,Left.applied] at e
  unfold X
  rw [mulVec_add,mulVec_smul]
  exact e

lemma unique_rel [IsAlgClosed K] (D : Direction d v) (hs : Stable d v) (Y : Exchange d v)
    (R : Relation d v) {a b : Vec 3 K} (r : Rel d v R.z R.w a b)
    {k : Fin 3} (hk : R.x k ≠ 0) (ak : a k = 0) : a = 0 ∧ b = 0 := by
  have det := determinant D hs Y R r
  let t := R.y k / R.x k
  have hb : b = t • a := multiple hk ak det
  by_cases ha : a = 0
  · exact ⟨ha,by rw [hb,ha,smul_zero]⟩
  have hy := right_multiple ha hb det
  have hv : R.z + t • R.w ∉ K ∙ v := by
    intro h
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
    have q := congrArg (fun x => R.l ⬝ᵥ x) e
    simp only [dotProduct_smul,dotProduct_add,R.lv,R.lw,smul_zero,add_zero] at q
    exact R.hz q.symm
  obtain ⟨f,nf,fv,fz⟩ := common_kernel (Placement.row v) (Placement.row (R.z + t • R.w))
  have H : Axis v f (R.z + t • R.w) :=
    ⟨nf,(dotProduct_comm _ _).trans fv,(dotProduct_comm _ _).trans fz,hv⟩
  have h₁ := killed R (a := R.x) (t := t) (by rw [← hy]; exact R.eq)
  have h₂ := killed R (a := a) (t := t) (by rw [← hb]; exact r)
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (one D H h₁ h₂ R.nx)
  rw [← e,Pi.smul_apply,smul_eq_mul] at ak
  exact False.elim (ha (e.symm.trans (by rw [(mul_eq_zero.mp ak).resolve_right hk,zero_smul])))

end
end MatrixAlgebras.R017773.Flags
