import Catalogue.IwahoriHeckeAlgebras
import Mathlib.Data.List.Indexes
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the Iwahori-Hecke algebra of `S_3` at `q = -1` has border rank at least eight over `ℂ`: the degree-one Koszul flattening of its structure tensor with the first factor restricted to three integer linear forms has a nonsingular `15 × 15` submatrix, so `15 ≤ 2` times the border rank. -/

namespace IwahoriHeckeAlgebras.R004606
open OpenTanuki Catalogue

theorem hl : (IwahoriHeckeAlgebras.TypeA.perms 3).length = 6 := by decide

/-- The basis element of index `k`. -/
def e (k : Fin 6) : Fin ((IwahoriHeckeAlgebras.TypeA.perms 3).length) := Fin.cast hl.symm k

/-- The structure constants at `q = -1` as integers. -/
def T : Tensor (IwahoriHeckeAlgebras.TypeA.perms 3).length (IwahoriHeckeAlgebras.TypeA.perms 3).length
    (IwahoriHeckeAlgebras.TypeA.perms 3).length ℤ := fun a b c =>
  ((IwahoriHeckeAlgebras.TypeA.structurePoly 3 a b c).mapIdx fun k (t : ℤ) => t * (-1) ^ k).sum

/-- Three integer linear forms on the algebra. -/
def forms (i : Fin 3) (x : Fin ((IwahoriHeckeAlgebras.TypeA.perms 3).length)) : ℤ :=
  (([[-1, 0, -1, -1, -1, -1], [1, 0, 1, -1, 0, 1], [1, 0, 0, 0, 0, 1]] : List (List ℤ)).getD i.val []).getD x.val 0

theorem cast_sum_mapIdx (L : List ℤ) :
    (((L.mapIdx fun k (t : ℤ) => t * (-1) ^ k).sum : ℤ) : ℂ) =
      (L.mapIdx fun k (t : ℤ) => (t : ℂ) * (-1 : ℂ) ^ k).sum := by
  rw [List.mapIdx_eq_ofFn, List.mapIdx_eq_ofFn, List.sum_ofFn, List.sum_ofFn]
  push_cast
  rfl

theorem tensor_cast : IwahoriHeckeAlgebras.TypeA.tensor 3 ℂ (-1) =
    fun a b c => ((T a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [IwahoriHeckeAlgebras.TypeA.tensor, T]
  exact (cast_sum_mapIdx _).symm

theorem main  :
    8 ≤ OpenTanuki.bilinearBorderRank (Catalogue.iwahoriHeckeMultiplicationTypeA 3 ℂ (-1 : ℂ)) := by
  refine le_of_le_of_eq ?_ (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).symm
  rw [tensor_cast]
  have h := le_borderRank_of_int_koszul ℂ T forms
    ![(0, e 0), (0, e 1), (0, e 2), (0, e 3), (0, e 4), (0, e 5), (1, e 0), (1, e 1), (1, e 2), (1, e 3), (1, e 4), (2, e 0), (2, e 1), (2, e 2), (2, e 3)]
    ![((0, 1), e 0), ((0, 1), e 1), ((0, 1), e 2), ((0, 1), e 3), ((0, 1), e 4), ((0, 1), e 5), ((0, 2), e 0), ((0, 2), e 1), ((0, 2), e 2), ((0, 2), e 3), ((0, 2), e 4), ((0, 2), e 5), ((1, 2), e 0), ((1, 2), e 1), ((1, 2), e 2)]
    ![![-264, -176, -110, -88, -121, -99, 198, 110, 308, 22, 88, 231, 165, 33, -33],
      ![204, 124, 76, 62, 83, 69, -174, -70, -286, 16, -104, -201, -135, -27, 39],
      ![180, 112, 58, 56, 59, 57, -138, -76, -220, -26, -62, -189, -123, -51, 15],
      ![-117, -53, -41, -43, -40, -42, 126, 56, 176, -26, 70, 141, 75, 15, -51],
      ![15, 13, 25, 23, 26, 24, -6, -10, -22, 40, 4, 9, 9, 15, 15],
      ![-51, -53, -41, -43, -40, -42, -6, -10, 44, -26, 4, 9, 9, 15, 15],
      ![195, 103, 61, 35, 107, 81, -144, -130, -220, 58, -80, -114, -114, 30, 96],
      ![-171, -91, -43, -29, -83, -69, 174, 136, 286, -16, 104, 168, 168, -6, -72],
      ![-306, -186, -81, -93, -174, -153, 294, 204, 462, -90, 156, 318, 219, 24, -141],
      ![270, 168, 87, 117, 138, 135, -306, -180, -462, 126, -192, -300, -201, 6, 171],
      ![171, 91, 43, 29, 83, 69, -174, -136, -286, 16, -104, -234, -168, -60, 72],
      ![-111, -39, -9, -3, -45, -39, 216, 162, 264, -54, 120, 204, 138, -12, -144],
      ![237, 157, 109, 95, 116, 102, -108, -70, -286, 16, -104, -201, -135, -27, 39],
      ![-177, -105, -75, -69, -78, -72, 150, 96, 264, -54, 120, 171, 105, 21, -45],
      ![-18, -20, -8, -10, -7, -9, -6, -10, 44, 40, 4, 9, 9, 15, 15]] 66 (by decide +kernel) (by norm_num)
  norm_num at h
  omega

end IwahoriHeckeAlgebras.R004606