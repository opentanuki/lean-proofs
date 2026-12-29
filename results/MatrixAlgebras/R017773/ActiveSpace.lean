import MatrixAlgebras.R017773.ActiveRows
import MatrixAlgebras.R017773.MovingRelations
import MatrixAlgebras.R017773.TwoInterp
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v k : Vec 3 ℂ} (F : Pair d v)
variable {i : Fin 21}

lemma cluster_dim (hi : i ∈ F.still) : Module.finrank ℂ (VS d (F.cluster i)) ≤ 2 := by
  classical
  have cnt : (F.cluster i).card ≤ 2 := by
    apply two_fixed (d := d) (fun h => Reduction.no_atoms d ⟨2,h⟩)
      (point d v i) (F.R.nonzero i)
    intro j hj z
    obtain ⟨hj,e⟩ := (F.mem_cluster i j).mp hj
    obtain ⟨gj,fix⟩ := (F.mem_still j).mp hj
    exact Submodule.mem_span_singleton_trans (fix z)
      ((F.parameter_iff ((F.mem_still i).mp hi).1 gj).mp e)
  let M := Fintype.linearCombination ℂ (fun j : F.cluster i => V d j.val)
  have sub : VS d (F.cluster i) ≤ M.range := by
    unfold M
    rw [Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  have u := (Submodule.finrank_mono sub).trans M.finrank_range_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at u
  exact u.trans cnt

def matrixRows (L : Submodule ℂ (Vec 3 ℂ)) : (Fin 3 → ↥L) →ₗ[ℂ] Mat ℂ where
  toFun f := of (fun a => (f a).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rows_equal (L : Submodule ℂ (Vec 3 ℂ)) (T : Submodule ℂ (Mat ℂ))
    (in_T : ∀ s ∈ L, ∀ z, vecMulVec z s ∈ T) (big : 2 ≤ Module.finrank ℂ L)
    (small : Module.finrank ℂ T ≤ 6) : ∀ M ∈ T, ∀ a, M a ∈ L := by
  have sub : (matrixRows L).range ≤ T := by
    rintro _ ⟨f,rfl⟩
    have eq : matrixRows L f = ∑ i, vecMulVec (Pi.single i 1) (f i).val := by
      ext a b
      simp [matrixRows,Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
    rw [eq]
    exact T.sum_mem (fun j _ => in_T _ (f j).property _)
  have inj : Function.Injective (matrixRows L) :=
    fun _ _ h => funext fun j => Subtype.ext (congrArg (fun A : Mat ℂ => A j) h)
  have eq : (matrixRows L).range = T := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi_fintype]
    simp
    omega
  rw [← eq]
  rintro _ ⟨f,rfl⟩ a
  exact (f a).property

lemma row_test {I : Support 21} {s x : Vec 3 ℂ}
    (hs : ∀ z, vecMulVec z s ∈ VS d I ⊔ VS d F.moving)
    (small : Module.finrank ℂ (VS d I) ≤ 2)
    (h : ∀ M ∈ VS d F.moving, M *ᵥ x = 0) : s ⬝ᵥ x = 0 := by
  by_contra ne
  let G := (evaluate x).comp (VS d I).subtype
  have sur : Function.Surjective G := by
    intro z
    obtain ⟨Y,hy,M,hm,e⟩ := Submodule.mem_sup.mp (hs ((s ⬝ᵥ x)⁻¹ • z))
    have eq := congrArg (fun T : Mat ℂ => T *ᵥ x) e
    rw [add_mulVec,h M hm,add_zero,Frame.outer_mulVec,smul_inv_smul₀ ne] at eq
    exact ⟨⟨Y,hy⟩,eq⟩
  have lim := G.finrank_range_le
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,show Module.finrank ℂ (Vec 3 ℂ) = 3 by simp [Vec]] at lim
  omega

end
end MatrixAlgebras.R017773.CubicCode.Pair

