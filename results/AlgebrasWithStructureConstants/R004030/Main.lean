import Catalogue.AlgebrasWithStructureConstants
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import OpenTanuki.Catalogue.SignedSchoolbook
import OpenTanuki.Border.Degeneration
import OpenTanuki.Catalogue.IntegerCertificate
import Catalogue.RankHelpers.BilinearQuantities
import Mathlib.RingTheory.Localization.FractionRing

namespace AlgebrasWithStructureConstants.R004030
open OpenTanuki Catalogue Polynomial

/-- A polynomial degeneration: the `W`-shaped part `x_0 y_0 e_1 + (x_0 y_1 + x_1 y_0) e_2` is the limit
of two products, and the remaining products are rank one. -/
theorem border_le : borderRank (Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)]) ≤ 4 := by
  classical
  let ι : ℂ[X] →+* FractionRing ℂ[X] := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hX : ι Polynomial.X ≠ 0 := fun h =>
    Polynomial.X_ne_zero (IsFractionRing.injective ℂ[X] (FractionRing ℂ[X]) (h.trans (map_zero ι).symm))
  refine HasPolynomialDegeneration.borderRank_le ⟨fun i j o => Polynomial.C (Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)] i j o) +
    Polynomial.X * Polynomial.C (Tensor.ofProducts ℂ 5 [((1, 1), 2), ((1, 0), 1), ((0, 1), 1)] i j o) +
    Polynomial.X ^ 2 * Polynomial.C (Tensor.ofProducts ℂ 5 [((1, 1), 1)] i j o), ?_, ⟨?_⟩⟩
  · intro i j o
    simp
  · refine { a := ![![1, ι Polynomial.X, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]], b := ![![1, ι Polynomial.X, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]], c := ![![0, 1, (ι Polynomial.X)⁻¹, 0, 0], ![0, 0, -(ι Polynomial.X)⁻¹, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 1, 0, 0]],
               coefficients := fun i j o => ?_ }
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [Tensor.ofProducts, Fin.sum_univ_succ, ι, pow_two]

theorem lower : 4 ≤ borderRank (Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)]) := by
  have h := le_borderRank_of_int_first ℂ (Tensor.ofProducts ℤ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)]) (![1, 0, 4, 3] : Fin 4 → Fin 5)
    (![(0, 2), (0, 1), (3, 2), (4, 2)] : Fin 4 → Fin 5 × Fin 5) (fun x y => (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) x y) (1)
    (by decide +kernel) (by norm_num)
  have e : (fun i j o => ((Tensor.ofProducts ℤ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)] i j o : ℤ) : ℂ)) = Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)] := by
    funext i j o
    exact (Tensor.ofProducts_eq_cast ℂ 5 _ i j o).symm
  rwa [e] at h

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.structureConstantMultiplication 5 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)])) = 4 := by
  unfold Catalogue.structureConstantMultiplication
  rw [Phase1.bilinearBorderRank_structAlg]
  exact le_antisymm border_le lower

end AlgebrasWithStructureConstants.R004030