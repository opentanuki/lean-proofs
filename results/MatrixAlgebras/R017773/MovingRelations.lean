import MatrixAlgebras.R017773.CubicAnother

/-! A full-support relation on the moving labels supplies three
independent relations on their second matrices. -/
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} (F : Pair d v)

def movingSpan : Submodule ℂ (Mat ℂ) :=
  Submodule.span ℂ (V d '' (F.moving : Set (Fin 21)))

def movingSlice (j : Fin 21) : Submodule ℂ (Mat ℂ) where
  carrier := {T | (fun b => vecMulVec (point d v j) (T b)) ∈ H d v F.moving}
  zero_mem' := by
    change (fun _ : Fin 3 => vecMulVec (point d v j) (0 : Vec 3 ℂ)) ∈ H d v F.moving
    simp only [vecMulVec_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro T L hT hL
    change (fun b => vecMulVec (point d v j) (T b + L b)) ∈ H d v F.moving
    simp only [vecMulVec_add]
    exact Submodule.add_mem _ hT hL
  smul_mem' := by
    intro c T hT
    change (fun b => vecMulVec (point d v j) (c • T b)) ∈ H d v F.moving
    simp only [vecMulVec_smul]
    exact Submodule.smul_mem _ _ hT

def movingSum := Fintype.linearCombination ℂ (fun i : F.moving => V d i.val)

lemma moving_dim : Module.finrank ℂ F.movingSpan + Module.finrank ℂ F.movingSum.ker =
    F.moving.card := by
  have eq : F.movingSum.range = F.movingSpan := by
    rw [movingSum,Fintype.range_linearCombination,movingSpan]
    congr 1
    ext X
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [← eq,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi,Fintype.card_coe]

structure ActiveRelation where
  f : Fin 21 → ℂ
  relation : f ∈ (Lifting.eval d v).ker
  supp : ∀ i, f i ≠ 0 ↔ i ∈ F.moving

lemma activeRelation (le : Module.finrank ℂ (residual d v) ≤ 1)
    (move : F.moving.Nonempty) : Nonempty F.ActiveRelation := by
  obtain ⟨i,hi⟩ := move
  obtain ⟨a,b,h⟩ := F.moves hi
  exact ⟨⟨_,(F.in_kernel a b).2,fun _ => ⟨fun h' => F.active h',F.master_ne le h⟩⟩⟩

lemma still_diff {i j} (hi : i ∈ F.moving) (hj : j ∈ F.still) :
    F.param i ≠ F.param j := by
  obtain ⟨gi,mi⟩ := (F.mem_moving _).mp hi
  obtain ⟨gj,fj⟩ := (F.mem_still _).mp hj
  obtain ⟨z,hz⟩ := not_forall.mp mi
  intro eq
  have par := (F.parameter_iff gi gj).mp eq
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp par
  have nc : c ≠ 0 := fun h => F.R.nonzero j (by rw [← hc,h,zero_smul])
  have mem := Submodule.mem_span_singleton_trans (fj z) par
  change U d j *ᵥ z ∈ ℂ ∙ point d v i at mem
  rw [← PairLines.proportional F.R.stable (F.R.nonzero i) hc hz,smul_mulVec] at mem
  apply hz
  change U d i *ᵥ z ∈ ℂ ∙ point d v i
  simpa [inv_smul_smul₀ nc] using Submodule.smul_mem _ c⁻¹ mem

namespace ActiveRelation
variable {F} (R : F.ActiveRelation)

lemma eval_zero (u : Vec 3 ℂ) (b e : Fin 3) :
    (∑ i, (u ⬝ᵥ point d v i) * V d i b e * R.f i) = 0 := by
  have eq (a) : (∑ i, point d v i a * V d i b e * R.f i) = 0 :=
    congrArg (fun T : Triple ℂ => T b a e) (LinearMap.mem_ker.mp R.relation)
  simp only [dotProduct,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,← mul_assoc (point d v _ _),eq,mul_zero,sum_const_zero]

include R in
lemma third {i j} (hi : i ∈ F.moving) (hj : j ∈ F.moving) (ij : F.param i ≠ F.param j) :
    ∃ k ∈ F.moving, F.param i ≠ F.param k ∧ F.param j ≠ F.param k := by
  classical
  by_contra! two
  obtain ⟨gi,mi⟩ := (F.mem_moving _).mp hi
  have gj := ((F.mem_moving _).mp hj).1
  obtain ⟨z,hz⟩ := not_forall.mp mi
  obtain ⟨u,ui,uj,_⟩ := F.interp gi gj gj ij ij
  let g := fun l => if F.param i = F.param l then R.f l else 0
  have id (l) (a) :
      (u ⬝ᵥ point d v i) * (point d v l a * g l) =
        point d v i a * ((u ⬝ᵥ point d v l) * R.f l) := by
    by_cases h : R.f l = 0
    · simp [g,h]
    have hl := (R.supp _).mp h
    have gl := ((F.mem_moving _).mp hl).1
    by_cases eq : F.param i = F.param l
    · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((F.parameter_iff gi gl).mp eq)
      simp only [g,ite_eq_left eq,← hc,dotProduct_smul,Pi.smul_apply,smul_eq_mul]
      ring
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((F.parameter_iff gj gl).mp (two l hl eq))
    simp only [g,ite_eq_right eq,← hc,dotProduct_smul,uj,smul_zero,mul_zero,zero_mul]
  have kg : g ∈ (Lifting.eval d v).ker := by
    apply LinearMap.mem_ker.mpr
    funext b
    ext a e
    change (∑ l, point d v l a * V d l b e * g l) = 0
    apply mul_left_cancel₀ ui
    rw [mul_zero]
    refine Eq.trans ?_ (show point d v i a * (∑ l, (u ⬝ᵥ point d v l) * V d l b e * R.f l) =
      0 by rw [R.eval_zero,mul_zero])
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun l _ => by linear_combination V d l b e * id l a
  have supp (l) (h : g l ≠ 0) : point d v l ∈ ℂ ∙ point d v i := by
    have e : F.param i = F.param l := by by_contra bad; simp [g,bad] at h
    have nz : R.f l ≠ 0 := by simpa [g,e] using h
    exact (F.parameter_iff gi ((F.mem_moving _).mp ((R.supp _).mp nz)).1).mp e
  have hg := ThreeActive.moving_independent F.R hz kg supp
  exact (R.supp i).mpr hi (by simpa [g] using congrFun hg i)

include R in
lemma total (move : F.moving.Nonempty) (u : Vec 3 ℂ)
    (zero : ∀ i ∈ F.moving, u ⬝ᵥ point d v i = 0) : u = 0 := by
  obtain ⟨i,hi⟩ := move
  obtain ⟨j,hj,diff⟩ := F.another hi
  obtain ⟨k,hk,ik,jk⟩ := R.third hi hj diff.symm
  have act (l) (hl : l ∈ F.moving) := ((F.mem_moving _).mp hl).1
  obtain ⟨a,ai,aj,ak⟩ := F.interp (act i hi) (act j hj) (act k hk) diff.symm ik
  exact Family.dual_zero ai aj ak (F.R.nonzero j)
    (fun h => jk ((F.parameter_iff (act j hj) (act k hk)).mpr h))
    ((dotProduct_comm _ _).trans (zero i hi)) ((dotProduct_comm _ _).trans (zero j hj))
    ((dotProduct_comm _ _).trans (zero k hk))

def weight : Vec 3 ℂ →ₗ[ℂ] (↥F.moving → ℂ) where
  toFun u i := (u ⬝ᵥ point d v i.val) * R.f i.val
  map_add' x y := by funext i; simp [add_dotProduct,add_mul]
  map_smul' t x := by funext i; simp [smul_dotProduct,mul_assoc]

lemma weight_inj (move : F.moving.Nonempty) : Function.Injective R.weight := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  apply R.total move
  intro i hi
  exact (mul_eq_zero.mp (show (u ⬝ᵥ point d v i) * R.f i = 0 from congrFun hu ⟨i,hi⟩)).resolve_right
    ((R.supp i).mpr hi)

lemma weight_le : R.weight.range ≤ F.movingSum.ker := by
  rintro _ ⟨u,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext b e
  rw [movingSum,Fintype.linearCombination_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
  rw [← R.eval_zero u b e,← sum_subset (subset_univ F.moving)
    (fun i _ hi => by rw [not_ne_iff.mp (mt (R.supp i).mp hi),mul_zero])]
  refine Eq.trans ?_ (sum_attach F.moving
    (fun i => (u ⬝ᵥ point d v i) * V d i b e * R.f i))
  apply sum_congr rfl
  intro i _
  change (u ⬝ᵥ point d v i.val) * R.f i.val * V d i.val b e = _
  exact mul_right_comm _ _ _

lemma weight_dim (move : F.moving.Nonempty) : Module.finrank ℂ R.weight.range = 3 := by
  rw [LinearMap.finrank_range_of_inj (R.weight_inj move)]
  simp [Vec]

end ActiveRelation

theorem moving_five (le : Module.finrank ℂ (residual d v) ≤ 1) (move : F.moving.Nonempty)
    (m : F.moving.card ≤ 8) : Module.finrank ℂ F.movingSpan ≤ 5 := by
  obtain ⟨R⟩ := F.activeRelation le move
  have h := Submodule.finrank_mono R.weight_le
  rw [R.weight_dim move] at h
  have := F.moving_dim
  omega

end
end MatrixAlgebras.R017773.CubicCode.Pair
