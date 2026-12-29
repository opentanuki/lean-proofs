import MatrixAlgebras.R017773.ActiveFive
import MatrixAlgebras.R017773.MovingFive
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v k : Vec 3 ℂ} (F : Pair d v)
variable {i : Fin 21}

theorem rows_small (Q : OneWord.Factor d v) (le : Module.finrank ℂ (residual d v) ≤ 1)
    (move : F.moving.Nonempty) (m : F.moving.card ≤ 8) {k : Vec 3 ℂ} (nk : k ≠ 0)
    (kill : ∀ i ∈ F.moving, point d k i = 0)
    (rows : ∀ i ∈ F.still, ∃ s ∈ RowSpace d (F.cluster i) F.moving k,
      s ≠ 0 ∧ GoodRow F i s ∧ s ᵥ* Q.A ∈ ℂ ∙ point d v i)
    (i) (hi : i ∈ F.still) : Module.finrank ℂ (RowSpace d (F.cluster i) F.moving k) ≤ 1 := by
  by_contra! big
  obtain ⟨s,_,ns,hs,_⟩ := rows i hi
  have ge := F.five_if_large Q nk kill rows hi big
  have upper := F.moving_one le move m ge hi
  have lower := F.slice_large hi nk big ns hs
  omega

end
end MatrixAlgebras.R017773.CubicCode.Pair

