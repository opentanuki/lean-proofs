import Catalogue.TruncatedFreePreLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! Grafting in the truncated free pre-Lie algebra on rooted trees with at most `4` vertices has border rank at least `7`. A Koszul flattening of degree `1` of the restriction of the second mode to dimension `6` has a `31 × 31` submatrix with an integer inverse up to scale, which gives `31 ≤ 5 r` for the border rank `r`. -/

namespace TruncatedFreePreLieAlgebras.R004246
open OpenTanuki Catalogue Polynomial

theorem h8 : (TruncatedFreePreLieAlgebras.basisTrees 4).length = 8 := by decide

/-- The integer structure constants, indexed by `Fin 8`. -/
def Tz : Tensor 8 8 8 ℤ := fun a b c =>
  TruncatedFreePreLieAlgebras.tensor 4 ℤ (Fin.cast h8.symm a) (Fin.cast h8.symm b) (Fin.cast h8.symm c)

theorem borderRank_cast3 {m m' : ℕ} (h : m = m') (T : Tensor m m m ℂ) :
    borderRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' ℂ) = borderRank T := by
  subst h
  rfl

theorem tensor_cast : borderRank (TruncatedFreePreLieAlgebras.tensor 4 ℂ) =
    borderRank (fun a b c => ((Tz a b c : ℤ) : ℂ)) := by
  rw [← borderRank_cast3 h8]
  congr 1

theorem lower : 7 ≤ borderRank (TruncatedFreePreLieAlgebras.tensor 4 ℂ) := by
  have h := le_borderRank_of_int_koszul ℂ (Tensor.cycle Tz)
    ![![0, -1, 0, -1, 1, 1, 1, 1], ![0, -1, 1, -1, 1, 1, -1, 1], ![0, 0, -1, 0, -1, -1, -1, -1], ![1, 0, 1, -1, 0, 1, 1, 0], ![0, 0, 0, 1, 0, -1, 1, -1], ![0, 0, -1, 0, 1, 0, 0, 0]]
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 1), (1, 2), (1, 4), (1, 5), (1, 6), (1, 7), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 6), (4, 2), (4, 4), (4, 5), (4, 6), (5, 2), (5, 4), (5, 5), (5, 6), (5, 7)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 2), 0), ((0, 2), 1), ((0, 3), 0), ((0, 3), 1), ((0, 3), 2), ((0, 3), 3), ((0, 4), 0), ((0, 4), 1), ((0, 5), 0), ((0, 5), 1), ((1, 2), 0), ((1, 3), 0), ((1, 3), 1), ((1, 3), 2), ((1, 3), 3), ((1, 4), 0), ((1, 5), 0), ((2, 3), 0), ((2, 3), 1), ((2, 3), 2), ((2, 4), 0), ((3, 4), 0), ((3, 4), 1), ((3, 4), 2), ((3, 4), 3), ((3, 5), 0), ((3, 5), 1), ((3, 5), 2), ((4, 5), 0)]
    ![![0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, -4, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 2, -2, 4, 0, 2, 0, 0, -2, 4, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![2, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, -2, 0, 0, 2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, -2, -1, -1, 0, 0, 0, 2, 0, 0, 0, 0, -2], ![2, 2, -2, 0, 0, -2, 4, 0, 2, 0, 0, -2, 4, 2, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 2, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 2, -4, 0, -2, 0, 0, 2, -6, 0, 0, 0, 0, 0, 0, 2, 3, -1, 0, 0, -2, 0, 0, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, -2, 0, 0, -2, 4, 2, 0, 0, 0, -2, 4, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, -4], ![2, 2, -2, 0, 0, -2, 4, 0, 2, 0, 0, -2, 4, 2, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]]
    (2) (by decide +kernel) (by norm_num)
  have e : (fun i j o => ((Tensor.cycle Tz i j o : ℤ) : ℂ)) =
      Tensor.cycle (fun i j o => ((Tz i j o : ℤ) : ℂ) : Tensor 8 8 8 ℂ) := rfl
  rw [e, borderRank_cycle, ← tensor_cast] at h
  change 31 ≤ 5 * _ at h
  omega

theorem main  :
    7 ≤ OpenTanuki.bilinearBorderRank (Catalogue.truncatedPreLieGrafting 4 ℂ) := by
  refine le_of_le_of_eq ?_ (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).symm
  exact lower

end TruncatedFreePreLieAlgebras.R004246