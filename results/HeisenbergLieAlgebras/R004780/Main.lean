import Catalogue.HeisenbergLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities

namespace HeisenbergLieAlgebras.R004780
open OpenTanuki Catalogue

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.heisenbergLieBracket 2 ℂ)) = 4 := by
  have hb : StraightLine.quadraticComplexity (bilinearPolynomials (heisenbergLieBracket 2 ℂ)) =
      StraightLine.quadraticComplexity (Tensor.heisenberg ℂ 2).bilinearPolynomial := by
    rw [← HeisenbergLieAlgebras.tensor_eq_heisenberg]
    exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 2) _
      (Tensor.heisenberg_eq_cast ℂ 2) (μ := (![0, 0, 0, 0, 1] : Fin 5 → ℤ)) (r := 8)
      (![0, 1, 2, 3, 5, 6, 7, 8] : Fin 8 → Fin 10) (![7, 8, 5, 6, 2, 3, 0, 1] : Fin 8 → Fin 10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hm := Tensor.multiplicativeComplexity_le_quadraticComplexity (Tensor.heisenberg ℂ 2)
  have hu := (Tensor.quadraticComplexity_le_tensorRank (Tensor.heisenberg ℂ 2)).trans
    ((Tensor.tensorRank_le_card_support (Tensor.heisenberg ℤ 2) (Tensor.heisenberg ℂ 2)
      (fun u v o h => by rw [Tensor.heisenberg_eq_cast, h, Int.cast_zero])).trans
      (show _ ≤ 4 by decide +kernel))
  omega

end HeisenbergLieAlgebras.R004780