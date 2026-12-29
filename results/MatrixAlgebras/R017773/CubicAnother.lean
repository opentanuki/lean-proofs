import MatrixAlgebras.R017773.CubicDynamics
import MatrixAlgebras.R017773.ThreeProjection

/-! Moving labels occupy more than one parameter. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

lemma another {i} (hi : i ∈ F.moving) : ∃ j ∈ F.moving, F.param j ≠ F.param i := by
  by_contra! same
  obtain ⟨h,ne⟩ := (F.mem_moving i).mp hi
  obtain ⟨z,hz⟩ := not_forall.mp ne
  obtain ⟨a,b,hb⟩ := F.moves hi
  apply hb
  have eq := ThreeActive.moving_independent F.R hz (F.in_kernel a b).2 (by
    intro j hj
    have m := F.active hj
    exact (F.parameter_iff h ((F.mem_moving j).mp m).1).mp (same j m).symm)
  exact congrFun eq i

end Pair

end
end MatrixAlgebras.R017773.CubicCode

