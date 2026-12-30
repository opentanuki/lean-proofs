import Catalogue.Sl3LieAlgebra
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Basic.Complex.Basic

namespace SpecialLinearLieAlgebras.R004255
open OpenTanuki Catalogue

/-- The first factors of a decomposition of the bracket of `sl_3` with twenty terms. -/
def facA : Fin 20 → Fin 8 → ℤ := ![![1, 0, -1, 0, -1, 1, -2, 1],
      ![1, -1, 0, 0, -1, 1, 0, 0],
      ![0, 0, 0, 0, -1, 1, 0, 0],
      ![-1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, -1, 1, -2, 1],
      ![0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0],
      ![0, -1, 1, -1, 0, 0, 1, 1],
      ![0, 0, 1, -1, 0, 0, 1, 1],
      ![1, -1, 1, -1, -1, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -1, 1, -2, 1],
      ![0, 0, -1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0],
      ![1, -1, 0, -1, 0, 1, -1, 2],
      ![1, -1, 0, 0, 0, 1, -1, 2],
      ![0, -1, 1, -1, 1, 0, 1, 1],
      ![1, -1, 0, 0, 0, 0, -1, 2]]

/-- The second factors. -/
def facB : Fin 20 → Fin 8 → ℤ := ![![0, 0, 0, 0, -1, 1, -2, 1],
      ![-1, 1, -1, 1, 0, 0, 0, 0],
      ![0, 0, -1, 1, 0, 0, 0, 0],
      ![1, -1, 1, -1, -1, 1, 0, 0],
      ![1, 0, 0, 0, -1, 1, -2, 1],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, -1, 1, 0, 1, 1],
      ![0, -1, 1, -1, 1, 0, 1, 1],
      ![-1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0],
      ![1, 0, -1, 0, -1, 1, -2, 1],
      ![0, 0, 0, 0, -1, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![1, -1, 0, 0, 0, 0, -1, 2],
      ![1, -1, 0, -1, 0, 0, -1, 2],
      ![0, 0, 1, -1, 0, 0, 1, 1],
      ![1, -1, 0, -1, 0, 1, -1, 2]]

/-- The output coefficients. -/
def facC : Fin 20 → Fin 8 → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 1, 0, -1, 0, 1, 0, 0],
      ![1, -1, 1, 1, -1, -1, 0, 0],
      ![1, 0, 0, 0, 0, -1, 0, 0],
      ![-1, 0, 1, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, -1, -1, 1, 1],
      ![-1, 0, 0, 0, 0, 1, -1, -1],
      ![-1, -1, 1, 1, 0, 0, -1, 0],
      ![0, 1, 0, 0, -1, 0, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0],
      ![0, -1, 0, 1, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0, 1, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 1, 0, 0, 0],
      ![0, 0, 1, 0, -1, 0, 0, 1],
      ![0, 0, -1, -1, 1, 1, 0, -1],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0]]


theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.sl3LieBracket ℂ)) ≤ 20 := by
  have hb : StraightLine.quadraticComplexity (bilinearPolynomials (sl3LieBracket ℂ)) =
      StraightLine.quadraticComplexity (Tensor.slBracket ℂ 3).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  have hT : Tensor.slBracket ℂ 3 = fun i j o => ((Tensor.slBracket ℤ 3 i j o : ℤ) : ℂ) :=
    funext fun i => funext fun j => funext fun o => Tensor.slBracket_eq_cast ℂ 3 i j o
  rw [hT]
  exact (Tensor.quadraticComplexity_le_tensorRank _).trans
    (tensorRank_le_of_int ℂ (Tensor.slBracket ℤ 3) facA facB facC (by decide +kernel))

end SpecialLinearLieAlgebras.R004255