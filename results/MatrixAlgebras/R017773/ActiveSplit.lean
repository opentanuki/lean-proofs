import MatrixAlgebras.R017773.ActiveInterpolation

/-! Split an interpolating test into one fixed cluster plus moving labels.
The common kernel forces its column to be the selected fixed direction. -/
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} (F : Pair d v)
variable {i : Fin 21} {r : ℂ} {u k s : Vec 3 ℂ}
open Classical

lemma cluster_eval (hi : i ∈ F.still) (f : Fin 21 → ℂ)
    (supp : ∀ j ∉ F.cluster i, f j = 0) :
    ∃ Y ∈ VS d (F.cluster i), Lifting.eval d v f =
      fun b => vecMulVec (point d v i) (Y b) := by
  have prop (j) (hj : j ∈ F.cluster i) : ∃ c : ℂ, c • point d v i = point d v j := by
    obtain ⟨h,eq⟩ := (F.mem_cluster _ _).mp hj
    exact Submodule.mem_span_singleton.mp ((F.parameter_iff
      ((F.mem_still i).mp hi).1 ((F.mem_still j).mp h).1).mp eq)
  choose! c hc using prop
  refine ⟨∑ j ∈ F.cluster i, (f j * c j) • V d j,?_,?_⟩
  · exact Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  funext b
  ext a e
  change (∑ j, point d v j a * V d j b e * f j) =
    point d v i a * (∑ j ∈ F.cluster i, (f j * c j) • V d j) b e
  rw [← sum_subset (subset_univ (F.cluster i)) (fun j _ hj => by rw [supp j hj,mul_zero])]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun j hj => by rw [← hc _ hj,Pi.smul_apply,smul_eq_mul]; ring

lemma split_at (hi : i ∈ F.still)
    (active : ∀ j ∈ F.still, gamma d j (F.interpTest r u) ≠ 0 ↔ F.param i = F.param j)
    (z : Vec 3 ℂ) :
    ∃ Y ∈ VS d (F.cluster i), ∃ f : Fin 21 → ℂ, (∀ j ∉ F.moving, f j = 0) ∧
      (∀ j ∈ F.moving, f j = F.interpLift r u z j) ∧
      (∀ b, z b • F.interpTest r u =
        Lifting.eval d v f b + vecMulVec (point d v i) (Y b)) := by
  let f (j) := if j ∈ F.moving then F.interpLift r u z j else 0
  have supp (j) (hj : j ∉ F.cluster i) : (F.interpLift r u z - f) j = 0 := by
    by_cases hm : j ∈ F.moving
    · simp [f,hm]
    simp [f,hm,F.interp_support active z j hm hj]
  obtain ⟨Y,hY,e⟩ := F.cluster_eval hi _ supp
  refine ⟨Y,hY,f,fun j hj => ite_eq_right hj,fun j hj => ite_eq_left hj,fun b => ?_⟩
  rw [map_sub,F.interp_lift] at e
  have eq := congrFun e b
  rw [Pi.sub_apply] at eq
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)


lemma project_vs (f : Fin 21 → ℂ) (hf : ∀ j ∉ F.moving, f j = 0)
    (T : Mat ℂ) (e : Lifting.eval d v f = fun b => vecMulVec (point d v i) (T b)) :
    T ∈ VS d F.moving := by
  obtain ⟨a,ha⟩ := nonzero_coord (F.R.nonzero i)
  have eq : T = ∑ j ∈ F.moving, (point d v j a * f j / point d v i a) • V d j := by
    ext b c
    apply mul_left_cancel₀ ha
    have h : (∑ j, point d v j a * V d j b c * f j) = point d v i a * T b c :=
      congrArg (fun X : Triple ℂ => X b a c) e
    rw [← h,← sum_subset (subset_univ F.moving) (fun j _ hj => by rw [hf j hj,mul_zero])]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => by field_simp
  rw [eq]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)

lemma kernel_at (nk : k ≠ 0) (kill : ∀ j ∈ F.moving, point d k j = 0)
    (hi : i ∈ F.still)
    (active : ∀ j ∈ F.still, gamma d j (F.interpTest r u) ≠ 0 ↔ F.param i = F.param j) :
    ∃ s, F.interpTest r u = vecMulVec (point d v i) s ∧ vecMulVec k s ∈ VS d (F.cluster i) := by
  obtain ⟨Y,hY,f,hf,ef,eq⟩ := F.split_at hi active k
  have zero : f = 0 := by
    funext j
    by_cases hj : j ∈ F.moving
    · rw [ef j hj,interpLift,kill j hj,dotProduct_zero,mul_zero]
      rfl
    exact hf j hj
  simp only [zero,map_zero,Pi.zero_apply,zero_add] at eq
  obtain ⟨b,hb⟩ := nonzero_coord nk
  let s := (k b)⁻¹ • Y b
  have e : F.interpTest r u = vecMulVec (point d v i) s := by
    unfold s
    rw [vecMulVec_smul,← eq,inv_smul_smul₀ hb]
  refine ⟨s,e,?_⟩
  have he : vecMulVec k s = Y := by
    obtain ⟨a,ha⟩ := nonzero_coord (F.R.nonzero i)
    ext c l
    have h := eq c
    rw [e] at h
    have key : k c * (point d v i a * s l) = point d v i a * Y c l := congrArg
      (fun X : Mat ℂ => X a l) h
    apply mul_left_cancel₀ ha
    rw [vecMulVec_apply,← key]
    ring
  exact he.symm ▸ hY

lemma row_sym (Q : OneWord.Factor d v) (e : F.interpTest r u = vecMulVec (point d v i) s) :
    s ᵥ* Q.A ∈ ℂ ∙ point d v i := by
  obtain ⟨a,ha⟩ := Joint.normalize (F.R.nonzero i)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨s ⬝ᵥ (Q.A *ᵥ a),?_⟩
  funext j
  have h := Q.valid _ (F.interp_mem r u) a (Pi.single j 1)
  rw [e,Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_smul,dotProduct_smul,ha,
    smul_eq_mul,smul_eq_mul,mul_one,single_one_dotProduct,dotProduct_mulVec,
    dotProduct_single_one] at h
  exact h.symm


theorem row_split (Q : OneWord.Factor d v) {k : Vec 3 ℂ} (nk : k ≠ 0)
    (kill : ∀ j ∈ F.moving, point d k j = 0) {i : Fin 21} (hi : i ∈ F.still)
    {r : ℂ} {u : Vec 3 ℂ}
    (active : ∀ j ∈ F.still, gamma d j (F.interpTest r u) ≠ 0 ↔ F.param i = F.param j) :
    ∃ s ∈ RowSpace d (F.cluster i) F.moving k, s ≠ 0 ∧ GoodRow F i s ∧
      s ᵥ* Q.A ∈ ℂ ∙ point d v i ∧ F.interpTest r u = vecMulVec (point d v i) s := by
  obtain ⟨s,eq,hk⟩ := F.kernel_at nk kill hi active
  have ns : s ≠ 0 := by
    intro h
    apply (active i hi).mpr rfl
    rw [eq,h,vecMulVec_zero]
    exact map_zero (External.gammaForm d i)
  have both (z : Vec 3 ℂ) : ∃ Y ∈ VS d (F.cluster i),
      vecMulVec z s - Y ∈ VS d F.moving ∧
      (fun b => vecMulVec (point d v i) ((vecMulVec z s - Y) b)) ∈ H d v F.moving := by
    obtain ⟨Y,hY,f,hf,_,h⟩ := F.split_at hi active z
    have e : Lifting.eval d v f =
        fun b => vecMulVec (point d v i) ((vecMulVec z s - Y) b) := by
      funext b
      rw [eq_sub_of_add_eq (h b).symm,eq]
      ext a c
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
      ring
    refine ⟨Y,hY,F.project_vs f hf _ e,?_⟩
    rw [← e]
    exact criterion f hf (fun _ _ _ => rfl)
  refine ⟨s,⟨hk,fun z => ?_⟩,ns,fun z => ?_,F.row_sym Q eq,eq⟩
  · obtain ⟨Y,hY,h,_⟩ := both z
    exact Submodule.mem_sup.mpr ⟨Y,hY,_,h,by abel⟩
  obtain ⟨Y,hY,_,h⟩ := both z
  exact ⟨Y,hY,h⟩

end
end MatrixAlgebras.R017773.CubicCode.Pair

