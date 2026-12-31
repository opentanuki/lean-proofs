import Catalogue.MotzkinAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the Motzkin algebra `M_2(1)` has border rank at least thirteen over `ℂ`: the degree-one Koszul flattening of its structure tensor with the first factor restricted to three integer linear forms has a nonsingular `25 × 25` submatrix, so `25 ≤ 2` times the border rank. -/

namespace MotzkinAlgebras.R004260
open OpenTanuki Catalogue

theorem hl : Catalogue.motzkinNumber (2 * 2) = 9 := by decide +kernel

/-- The basis element of index `k`. -/
def e (k : Fin 9) : Fin (Catalogue.motzkinNumber (2 * 2)) := Fin.cast hl.symm k

/-- The structure constants at `x = 1` as integers. -/
def T : Tensor (Catalogue.motzkinNumber (2 * 2)) (Catalogue.motzkinNumber (2 * 2))
    (Catalogue.motzkinNumber (2 * 2)) ℤ := fun a b c =>
  if MotzkinAlgebras.stack 2 (MotzkinAlgebras.diagram 2 a) (MotzkinAlgebras.diagram 2 b) =
    MotzkinAlgebras.diagram 2 c then 1 else 0

/-- Three integer linear forms on the algebra. -/
def forms (i : Fin 3) (x : Fin (Catalogue.motzkinNumber (2 * 2))) : ℤ :=
  (([[0, -1, 0, -1, 1, 1, 1, 1, 0], [-1, 1, -1, 1, 1, -1, 1, 0, 0], [-1, 0, -1, -1, -1, -1, 1, 0, 1]] : List (List ℤ)).getD i.val []).getD x.val 0

theorem tensor_cast : MotzkinAlgebras.tensor 2 ℂ 1 = fun a b c => ((T a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [MotzkinAlgebras.tensor, T, one_pow]
  split_ifs <;> simp

theorem main  :
    13 ≤ OpenTanuki.bilinearBorderRank (Catalogue.motzkinMultiplication 2 ℂ (1 : ℂ)) := by
  refine le_of_le_of_eq ?_ (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).symm
  rw [tensor_cast]
  have h := le_borderRank_of_int_koszul ℂ T forms
    ![(0, e 0), (0, e 1), (0, e 2), (0, e 3), (0, e 4), (0, e 5), (0, e 6), (0, e 7), (0, e 8), (1, e 0), (1, e 1), (1, e 2), (1, e 3), (1, e 4), (1, e 5), (1, e 6), (1, e 7), (1, e 8), (2, e 0), (2, e 1), (2, e 2), (2, e 3), (2, e 4), (2, e 5), (2, e 6)]
    ![((0, 1), e 0), ((0, 1), e 1), ((0, 1), e 2), ((0, 1), e 3), ((0, 1), e 4), ((0, 1), e 5), ((0, 1), e 6), ((0, 1), e 7), ((0, 1), e 8), ((0, 2), e 1), ((0, 2), e 2), ((0, 2), e 3), ((0, 2), e 4), ((0, 2), e 5), ((0, 2), e 6), ((0, 2), e 7), ((0, 2), e 8), ((1, 2), e 0), ((1, 2), e 1), ((1, 2), e 2), ((1, 2), e 3), ((1, 2), e 4), ((1, 2), e 5), ((1, 2), e 6), ((1, 2), e 7)]
    ![![-8, 8, 0, 4, -4, -8, 8, 0, 0, 4, -4, 0, -2, 26, 0, -12, 0, -16, 4, -4, 0, -2, 10, 0, -12],
      ![0, 8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 16, -8, 0, 0, -12, 0, 0, 0, 0, 8, -8, 0],
      ![0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 16, 0, -8, 0, -12, 0, 0, 0, 0, 8, 0, -8],
      ![0, 0, 0, 2, -6, 0, 0, 0, 6, 6, -6, 0, -3, 18, 0, -6, 0, -12, 6, -6, 0, -3, 6, 0, -6],
      ![0, 0, 0, 0, -4, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, -12, 0, 0, 0, 0, -3, 0, 0],
      ![0, 0, 0, 0, 0, 8, 0, 0, -8, 0, 8, 0, 0, 8, -16, 0, 0, -4, 0, 8, 0, 0, 0, -8, 0],
      ![0, 0, 0, 0, 0, 0, 8, 0, -8, 0, 0, 8, 0, 8, 0, -16, 0, -4, 0, 0, 8, 0, 0, 0, -8],
      ![0, 0, 0, 6, -6, 0, 0, -6, 6, 6, -6, 0, -4, 18, 0, -6, 0, -12, 6, -6, 0, 0, 6, 0, -6],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0],
      ![0, -8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, -4, 8, 0, 0, -4, 0, 0, 0, 0, -12, 8, 0],
      ![0, 0, -8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, -4, 0, 8, 0, -4, 0, 0, 0, 0, -12, 0, 8],
      ![0, 0, 0, -2, -2, 0, 0, 0, 2, 2, -2, 0, -1, 6, 0, -2, 0, -4, 2, -2, 0, -1, 2, 0, -2],
      ![0, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, -4, 0, 0, 0, 0, -1, 0, 0],
      ![0, 0, 0, 0, 0, -8, 0, 0, 8, 0, -8, 0, 0, 12, 8, 0, 0, -12, 0, -8, 0, 0, 4, 0, 0],
      ![0, 0, 0, 0, 0, 0, -8, 0, 8, 0, 0, -8, 0, 12, 0, 8, 0, -12, 0, 0, -8, 0, 4, 0, 0],
      ![0, 0, 0, 2, -2, 0, 0, -2, 2, 2, -2, 0, 0, 6, 0, -2, 0, -4, 2, -2, 0, -4, 2, 0, -2],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -4, 0, 0, 0, 0, -4, 0, 0],
      ![0, 0, 8, 0, 0, -8, -8, 2, 6, -4, -4, -8, 1, 11, 8, 4, 0, -8, 4, -12, 0, -3, 15, 8, -12],
      ![0, 0, 0, 0, 0, -8, 0, 0, 8, 0, -8, 0, 0, 0, 8, 0, 0, 0, 0, -8, 0, 0, 0, 8, 0],
      ![0, 0, 0, 0, 0, 0, -8, 0, 8, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, 0, -8, 0, 0, 0, 8],
      ![0, 0, 0, -4, 4, 0, 0, 4, -4, -4, 4, 0, 0, -12, 0, 4, 0, 8, -4, 4, 0, 0, -4, 0, 4],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0],
      ![0, 8, 0, 0, 0, -8, 0, 0, 0, 0, -8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 0],
      ![0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 0, -8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, -8],
      ![0, 0, 0, -4, 4, 0, 0, 4, -4, -4, 4, 0, 8, -12, 0, 4, -8, 8, -4, 4, 0, 0, -4, 0, 4]] 8 (by decide +kernel) (by norm_num)
  norm_num at h
  omega

end MotzkinAlgebras.R004260