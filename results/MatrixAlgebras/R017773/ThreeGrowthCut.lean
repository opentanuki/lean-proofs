import MatrixAlgebras.R017773.ThreeGrowthDims

/-! Restricting a matrix of split evaluations to selected labels. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
noncomputable section

def sub (J : Finset Idx) (M : Labels Idx) : Labels J := fun i => M i.val

@[simp] lemma sub_tr (J : Finset Idx) (M : Labels Idx) :
    sub J (tr M) = tr (sub J M) := rfl

def project (J : Finset Idx) : Box Idx →ₗ[ℂ] Box J :=
  LinearMap.pi fun i => LinearMap.proj (i.1.val,i.2)

lemma sub_rank (J : Finset Idx) (M N : Labels Idx) :
    dim (sub J M) (sub J N) +
      Module.finrank ℂ ((mixed M N).mulVecLin.range ⊓ (project J).ker : Submodule ℂ (Box Idx)) =
        dim M N := by
  have eq : (mixed (sub J M) (sub J N)).mulVecLin = (project J).comp (mixed M N).mulVecLin := rfl
  rw [dim,Matrix.rank,eq,LinearMap.range_comp,map_dim]
  rfl

lemma cut_rank (J : Finset Idx) (M N : Labels Idx) :
    dim M N ≤ dim (sub J M) (sub J N) + rowdim (sub Jᶜ M) := by
  let H := (mixed M N).mulVecLin.range ⊓ (project J).ker
  let e := (project Jᶜ).comp H.subtype
  have inj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    funext ⟨i,a⟩
    by_cases hi : i ∈ J
    · exact congrFun (show project J x.val = 0 from x.property.2) (⟨i,hi⟩,a)
    · exact congrFun hx (⟨i,mem_compl.mpr hi⟩,a)
  have le : e.range ≤ (mixed (sub Jᶜ M) (sub Jᶜ N)).mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := x.property.1
    exact ⟨y,congrArg (project Jᶜ) hy⟩
  have h := (Submodule.finrank_mono le).trans (dim_le (sub Jᶜ M) (sub Jᶜ N))
  rw [LinearMap.finrank_range_of_inj inj] at h
  conv => lhs; rw [← sub_rank J M N]
  exact Nat.add_le_add_left h _

lemma sum_sub (J : Finset Idx) (M : Labels Idx) :
    rowdim (sub J M) = ∑ i ∈ J, (M i).rank :=
  sum_attach J (fun i => (M i).rank)

lemma total_sub (J : Finset Idx) (M : Labels Idx) :
    rowdim M = rowdim (sub J M) + rowdim (sub Jᶜ M) := by
  rw [sum_sub,sum_sub,sum_add_sum_compl]

lemma small_sub (J : Finset Idx) (M : Labels Idx)
    (low : ∀ i ∈ J, (M i).rank ≤ 1) :
    rowdim (sub J M) ≤ J.card := by
  rw [sum_sub]
  exact (sum_le_sum low).trans (by simp)

end
end MatrixAlgebras.R017773.ThreeGrowth
