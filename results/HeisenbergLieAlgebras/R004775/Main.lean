import Catalogue.HeisenbergLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities

namespace HeisenbergLieAlgebras.R004775
open OpenTanuki Catalogue

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.heisenbergLieBracket 1 ℂ)) = 2 := by
  have hb : StraightLine.quadraticComplexity (bilinearPolynomials (heisenbergLieBracket 1 ℂ)) =
      StraightLine.quadraticComplexity (Tensor.heisenberg ℂ 1).bilinearPolynomial := by
    rw [← HeisenbergLieAlgebras.tensor_eq_heisenberg]
    exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 1) _
      (Tensor.heisenberg_eq_cast ℂ 1) (μ := (![0, 0, 1] : Fin 3 → ℤ)) (r := 4)
      (![0, 1, 3, 4] : Fin 4 → Fin 6) (![4, 3, 1, 0] : Fin 4 → Fin 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hm := Tensor.multiplicativeComplexity_le_quadraticComplexity (Tensor.heisenberg ℂ 1)
  have hu := (Tensor.quadraticComplexity_le_tensorRank (Tensor.heisenberg ℂ 1)).trans
    ((Tensor.tensorRank_le_card_support (Tensor.heisenberg ℤ 1) (Tensor.heisenberg ℂ 1)
      (fun u v o h => by rw [Tensor.heisenberg_eq_cast, h, Int.cast_zero])).trans
      (show _ ≤ 2 by decide +kernel))
  omega

end HeisenbergLieAlgebras.R004775