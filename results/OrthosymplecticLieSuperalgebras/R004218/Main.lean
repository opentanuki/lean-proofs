import Catalogue.OrthosymplecticLieSuperalgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, the bracket of the Lie superalgebra `𝔬𝔰𝔭(1|2)` has tensor rank at most `14`.
In the basis `E_11 - E_22`, `2 E_12`, `2 E_21`, `x_1`, `x_2` the structure constants are integers, and an
integer decomposition with `14` terms, checked entry by entry, gives the bound. -/

namespace OrthosymplecticLieSuperalgebras.R004218
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The structure constants of `𝔬𝔰𝔭(1|2)` over the integers. -/
def table : Tensor 5 5 5 ℤ := ![![![0, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, -2, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, -1]],
    ![![0, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![4, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 2, 0]],
    ![![0, 0, 2, 0, 0], ![-4, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 2], ![0, 0, 0, 0, 0]],
    ![![0, 0, 0, -1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, -2], ![0, -1, 0, 0, 0], ![1, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1], ![0, 0, 0, -2, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0]]]

set_option maxHeartbeats 40000000 in
/-- The structure constants over `ℂ` are the images of the integer table. -/
theorem tensor_cast [Invertible (2 : ℂ)] (a b c : Fin (1 * (2 * 1 + 1) + 2 * 1)) :
    OrthosymplecticLieSuperalgebras.tensor 1 ℂ a b c = (table a b c : ℂ) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [OrthosymplecticLieSuperalgebras.tensor, OrthosymplecticLieSuperalgebras.basisMat,
      OrthosymplecticLieSuperalgebras.coord, OrthosymplecticLieSuperalgebras.entry,
      OrthosymplecticLieSuperalgebras.unitMat, OrthosymplecticLieSuperalgebras.upperPairs,
      OrthosymplecticLieSuperalgebras.tri, OrthosymplecticLieSuperalgebras.parity, table,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- The left factors of the decomposition. -/
def leftZ : Fin 14 → Fin 5 → ℤ :=
  ![![-1, 2, 0, -1, -1],
    ![1, -2, -2, 1, 0],
    ![-1, 0, -2, 0, 1],
    ![-1, 0, -2, 0, 0],
    ![0, 0, 0, -1, -1],
    ![1, -2, 0, 0, 1],
    ![0, 0, 0, 0, -1],
    ![1, -1, 1, 0, 0],
    ![1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1],
    ![0, 2, 0, 1, 1],
    ![0, 0, -1, 0, 0],
    ![0, 0, -1, 0, 0],
    ![0, 1, 0, 0, 0]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 14 → Fin 5 → ℤ :=
  ![![0, 0, 0, 1, 1],
    ![0, 0, 0, 1, 0],
    ![-1, 1, -1, 0, 1],
    ![-2, 2, -2, -1, 2],
    ![-1, 0, -2, 0, 0],
    ![0, 0, 0, 0, -1],
    ![0, 0, 0, 0, -1],
    ![1, 0, 2, 1, -2],
    ![0, 0, 1, 0, 0],
    ![1, 0, 2, -1, 0],
    ![0, 0, 2, 0, 1],
    ![1, 0, 1, 0, 0],
    ![0, -2, 0, -1, 0],
    ![0, 0, 1, 0, 0]]

/-- The output factors of the decomposition. -/
def outZ : Fin 14 → Fin 5 → ℤ :=
  ![![-1, 0, 0, 1, -1],
    ![-1, -1, 0, 1, -1],
    ![0, 0, 0, -2, 0],
    ![0, -1, 0, 1, 0],
    ![0, 0, 0, -1, 0],
    ![1, -2, 0, -1, 2],
    ![0, -2, 1, 1, 2],
    ![0, 2, 0, 0, 0],
    ![0, -2, -2, 0, 0],
    ![0, 0, 0, -1, 1],
    ![0, 0, 0, 1, -1],
    ![0, -2, -2, 0, 0],
    ![-2, -2, 0, 0, 0],
    ![4, 4, 0, -4, 4]]

theorem decomp : ∀ a b c, table a b c = ∑ t, leftZ t a * rightZ t b * outZ t c := by
  decide +kernel

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.bilinearRank (Catalogue.orthosymplecticLieSuperbracket 1 ℂ) ≤ 14 := by
  have e : OpenTanuki.bilinearRank (Catalogue.orthosymplecticLieSuperbracket 1 ℂ) =
      tensorRank (OrthosymplecticLieSuperalgebras.tensor 1 ℂ) := algebraRank_structAlg _
  have hT : OrthosymplecticLieSuperalgebras.tensor 1 ℂ = fun a b c => (table a b c : ℂ) := by
    funext a b c
    exact tensor_cast a b c
  rw [e, hT]
  exact tensorRank_le_of_int ℂ table leftZ rightZ outZ decomp

end OrthosymplecticLieSuperalgebras.R004218