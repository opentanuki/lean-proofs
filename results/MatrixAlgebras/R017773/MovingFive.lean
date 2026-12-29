import MatrixAlgebras.R017773.MovingRelations

/-! In the five-dimensional case the inserted slice at a fixed
parameter has dimension at most one. Divide a relation coordinatewise
by the difference from that parameter. The two-dimensional space of
rows obtained from the pencil at that parameter maps to zero. -/
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} (F : Pair d v)

lemma slice_eval {j : Fin 21} {T : Mat ℂ} (mem : T ∈ F.movingSlice j) :
    ∃ f : ↥F.moving → ℂ, ∀ x : Vec 3 ℂ,
      F.movingSum (fun i => (x ⬝ᵥ point d v i.val) * f i) = (x ⬝ᵥ point d v j) • T := by
  obtain ⟨f,hf⟩ := mem
  refine ⟨f,fun x => ?_⟩
  ext b e
  have eq (a : Fin 3) :
      (∑ i : F.moving, point d v i.val a * V d i.val b e * f i) = point d v j a * T b e :=
    congrArg (fun C : Triple ℂ => C b a e) hf
  rw [movingSum,Fintype.linearCombination_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,dotProduct,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc,← eq,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma slice_mem {j : Fin 21} {T : Mat ℂ} (mem : T ∈ F.movingSlice j) :
    T ∈ F.movingSpan := by
  obtain ⟨x,hx⟩ := Joint.normalize (F.R.nonzero j)
  obtain ⟨f,hf⟩ := F.slice_eval mem
  have h := hf x
  rw [hx,one_smul] at h
  rw [← h,movingSum,Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,i.property,rfl⟩)

namespace ActiveRelation
variable {F} (R : F.ActiveRelation) {j : Fin 21}

def divide (j : Fin 21) : Vec 3 ℂ →ₗ[ℂ] (↥F.moving → ℂ) where
  toFun x i := R.weight x i / (F.param i.val - F.param j)
  map_add' x y := by funext i; simp [add_div]
  map_smul' t x := by funext i; simp [mul_div_assoc]

def insertMap (j : Fin 21) : Vec 3 ℂ →ₗ[ℂ] Mat ℂ :=
  F.movingSum.comp (R.divide j)

lemma at_dir (w : ↥F.relations) (j : Fin 21) (l : Fin 21) (hl : l ∈ F.G) :
    (F.dir (F.param j) w ⬝ᵥ point d v l) =
      (F.param l - F.param j) * (w.val.2 ⬝ᵥ point d v l) := by
  change (w.val.1 - F.param j • w.val.2) ⬝ᵥ point d v l = _
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,F.relation_value w l hl,sub_mul]

lemma insert_small (hj : j ∈ F.still) : Module.finrank ℂ (R.insertMap j).range ≤ 1 := by
  have sub : (F.dir (F.param j)).range ≤ (R.insertMap j).ker := by
    rintro _ ⟨w,rfl⟩
    have eq : R.divide j (F.dir (F.param j) w) = R.weight w.val.2 := by
      funext i
      have nz := sub_ne_zero.mpr (F.still_diff i.property hj)
      change ((F.dir (F.param j) w ⬝ᵥ point d v i.val) * R.f i.val) /
        (F.param i.val - F.param j) = (w.val.2 ⬝ᵥ point d v i.val) * R.f i.val
      rw [at_dir w j i.val ((F.mem_moving _).mp i.property).1,mul_assoc,mul_div_cancel_left₀ _ nz]
    change F.movingSum (R.divide j (F.dir (F.param j) w)) = 0
    rw [eq]
    exact R.weight_le (show R.weight w.val.2 ∈ R.weight.range from ⟨_,rfl⟩)
  have h := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (F.dir_inj _)] at h
  have dim := (R.insertMap j).finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ (Vec 3 ℂ) = 3 by simp [Vec]] at dim
  have := F.large
  omega

lemma slice_le (hj : j ∈ F.still) (sat : R.weight.range = F.movingSum.ker) :
    F.movingSlice j ≤ (R.insertMap j).range := by
  intro T mem
  obtain ⟨f,hf⟩ := F.slice_eval mem
  obtain ⟨C⟩ := F.chain
  let u := F.dir (F.param j) C.p
  have gj := ((F.mem_still _).mp hj).1
  have k : (fun i : F.moving => (u ⬝ᵥ point d v i.val) * f i) ∈ R.weight.range := by
    unfold u
    rw [sat,LinearMap.mem_ker,hf,at_dir _ _ _ gj,sub_self,zero_mul,zero_smul]
  obtain ⟨x,hx⟩ := k
  have eq : R.divide j x = (fun i : F.moving => (C.a ⬝ᵥ point d v i.val) * f i) := by
    funext i
    change R.weight x i / (F.param i.val - F.param j) = _
    rw [hx]
    change ((F.dir (F.param j) C.p ⬝ᵥ point d v i.val) * f i) /
      (F.param i.val - F.param j) = _
    rw [at_dir _ _ _ ((F.mem_moving _).mp i.property).1,mul_assoc,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr (F.still_diff i.property hj))]
  refine ⟨(C.a ⬝ᵥ point d v j)⁻¹ • x,?_⟩
  rw [map_smul,insertMap,LinearMap.comp_apply,eq,hf,inv_smul_smul₀ (C.weight_ne j gj)]

end ActiveRelation

theorem moving_one (le : Module.finrank ℂ (residual d v) ≤ 1) (move : F.moving.Nonempty)
    (m : F.moving.card ≤ 8) (ge : 5 ≤ Module.finrank ℂ F.movingSpan)
    {j : Fin 21} (hj : j ∈ F.still) : Module.finrank ℂ (F.movingSlice j) ≤ 1 := by
  obtain ⟨R⟩ := F.activeRelation le move
  have sat := Submodule.eq_of_le_of_finrank_le R.weight_le (by
    rw [R.weight_dim move]
    have := F.moving_dim
    omega)
  exact (Submodule.finrank_mono (R.slice_le hj sat)).trans (R.insert_small hj)

end
end MatrixAlgebras.R017773.CubicCode.Pair
