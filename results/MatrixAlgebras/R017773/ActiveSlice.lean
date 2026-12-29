import MatrixAlgebras.R017773.ActiveSpace
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v k : Vec 3 ℂ} (F : Pair d v)
variable {i : Fin 21}

def columnForm (S : Submodule ℂ (Vec 3 ℂ)) (k : Vec 3 ℂ) :
    ↥S →ₗ[ℂ] Mat ℂ where
  toFun s := vecMulVec k s.val
  map_add' _ _ := vecMulVec_add _ _ _
  map_smul' _ _ := vecMulVec_smul _ _ _

lemma column_inj (S : Submodule ℂ (Vec 3 ℂ)) (nk : k ≠ 0) :
    Function.Injective (columnForm S k) := by
  obtain ⟨a,ha⟩ := nonzero_coord nk
  intro u v e
  exact Subtype.ext (funext fun b => mul_left_cancel₀ ha (congrArg (fun M : Mat ℂ => M a b) e))

lemma two_rows (hi : i ∈ F.still) (nk : k ≠ 0) :
    Module.finrank ℂ (RowSpace d (F.cluster i) F.moving k) ≤ 2 := by
  let L := RowSpace d (F.cluster i) F.moving k
  have sub : (columnForm L k).range ≤ VS d (F.cluster i) := by
    rintro _ ⟨s,rfl⟩
    exact s.property.1
  have bound := (Submodule.finrank_mono sub).trans (F.cluster_dim hi)
  rwa [LinearMap.finrank_range_of_inj (column_inj L nk)] at bound

lemma slice_large (hi : i ∈ F.still) (nk : k ≠ 0)
    (big : 2 ≤ Module.finrank ℂ (RowSpace d (F.cluster i) F.moving k))
    {s : Vec 3 ℂ} (ns : s ≠ 0) (hs : GoodRow F i s) :
    2 ≤ Module.finrank ℂ (F.movingSlice i) := by
  let L := RowSpace d (F.cluster i) F.moving k
  have eq : (columnForm L k).range = VS d (F.cluster i) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨t,rfl⟩
      exact t.property.1
    rw [LinearMap.finrank_range_of_inj (column_inj L nk)]
    exact (F.cluster_dim hi).trans big
  obtain ⟨x,hx⟩ := normalize ns
  let E := (F.movingSlice i).map (evaluate x)
  have all : ℂ ∙ k ⊔ E = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨Y,hy,hm⟩ := hs z
    rw [← eq] at hy
    obtain ⟨t,rfl⟩ := hy
    refine Submodule.mem_sup.mpr ⟨(t.val ⬝ᵥ x) • k, Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      _, Submodule.mem_map_of_mem (show vecMulVec z s - columnForm L k t ∈ F.movingSlice i from hm),?_⟩
    change _ + (vecMulVec z s - vecMulVec k t.val) *ᵥ x = _
    rw [sub_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_comm s x,hx,one_smul,
      add_sub_cancel]
  have size := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ k) E
  rw [all,finrank_top,show Module.finrank ℂ (Vec 3 ℂ) = 3 by simp [Vec],finrank_span_singleton nk] at size
  have le : Module.finrank ℂ E ≤ Module.finrank ℂ (F.movingSlice i) := Submodule.finrank_map_le _ _
  omega

end
end MatrixAlgebras.R017773.CubicCode.Pair

