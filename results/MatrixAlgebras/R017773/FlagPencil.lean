import MatrixAlgebras.R017773.FlagOutput
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.SecondRelation

lemma intersect [IsAlgClosed K] {L : Type*} [AddCommGroup L] [Module K L]
    [Module.Finite K L] (M N : L →ₗ[K] Vec 3 K) (dim : Module.finrank K L ≤ 5)
    (sur : Function.Surjective M) (all : ∀ a : K, Function.Surjective (N - a • M)) :
    Module.finrank K (M.ker ⊓ N.ker : Submodule K L) ≤ 1 := by
  have size := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at size
  by_contra! high
  have sub : M.ker ≤ N.ker := by
    have eq : M.ker ⊓ N.ker = M.ker :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    exact inf_eq_left.mp eq
  obtain ⟨g,hg⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have right (x) : M (g x) = x := LinearMap.congr_fun hg x
  let T : Module.End K (Vec 3 K) := N.comp g
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u,hu⟩ := ha.exists_hasEigenvector
  have full : Function.Surjective (T - a • LinearMap.id : Module.End K (Vec 3 K)) := by
    intro x
    obtain ⟨y,hy⟩ := all a x
    have h : g (M y) - y ∈ M.ker := by rw [LinearMap.mem_ker,map_sub,right,sub_self]
    have z := LinearMap.mem_ker.mp (sub h)
    rw [map_sub,sub_eq_zero] at z
    refine ⟨M y,?_⟩
    change N (g (M y)) - a • M y = x
    rw [z]
    exact hy
  apply (Module.End.hasEigenvector_iff.mp hu).2
  apply LinearMap.injective_iff_surjective.mpr full
  rw [map_zero]
  exact sub_eq_zero.mpr hu.apply_eq_smul


def value (R : Relation d v) (B : ↥(Z d v)) : ↥(A R).range →ₗ[K] Vec 3 K :=
  (LinearMap.proj B).comp (A R).range.subtype

lemma combination (R : Relation d v) (B C : ↥(Z d v)) (a : K) :
    value R (C - a • B) = value R C - a • value R B := by
  apply LinearMap.ext
  rintro ⟨_,⟨p,rfl⟩⟩
  change A R p (C - a • B) = A R p C - a • A R p B
  change output d v p.1 R.z (C - a • B) + output d v p.2 R.w (C - a • B) =
    output d v p.1 R.z C + output d v p.2 R.w C -
      a • (output d v p.1 R.z B + output d v p.2 R.w B)
  have h (m : ↥(Z d v) →ₗ[K] Vec 3 K) : m (C - a • B) = m C - a • m B := by
    apply eq_sub_of_add_eq
    rw [← map_smul, ← map_add]
    exact congrArg m (sub_add_cancel C (a • B))
  rw [h,h,smul_add]
  abel

end
end MatrixAlgebras.R017773.Flags
