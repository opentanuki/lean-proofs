import Catalogue.HeisenbergLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities

namespace HeisenbergLieAlgebras.R004785
open OpenTanuki Catalogue

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.heisenbergLieBracket 3 ℂ)) = 6 := by
  have hb : StraightLine.quadraticComplexity (bilinearPolynomials (heisenbergLieBracket 3 ℂ)) =
      StraightLine.quadraticComplexity (Tensor.heisenberg ℂ 3).bilinearPolynomial := by
    rw [← HeisenbergLieAlgebras.tensor_eq_heisenberg]
    exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 3) _
      (Tensor.heisenberg_eq_cast ℂ 3) (μ := (![0, 0, 0, 0, 0, 0, 1] : Fin 7 → ℤ)) (r := 12)
      (![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12] : Fin 12 → Fin 14) (![10, 11, 12, 7, 8, 9, 3, 4, 5, 0, 1, 2] : Fin 12 → Fin 14)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hm := Tensor.multiplicativeComplexity_le_quadraticComplexity (Tensor.heisenberg ℂ 3)
  have hu := (Tensor.quadraticComplexity_le_tensorRank (Tensor.heisenberg ℂ 3)).trans
    ((Tensor.tensorRank_le_card_support (Tensor.heisenberg ℤ 3) (Tensor.heisenberg ℂ 3)
      (fun u v o h => by rw [Tensor.heisenberg_eq_cast, h, Int.cast_zero])).trans
      (show _ ≤ 6 by decide +kernel))
  omega

end HeisenbergLieAlgebras.R004785