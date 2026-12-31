import Catalogue.GeneralLinearLieSuperalgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, the supercommutator of the Lie superalgebra `𝔤𝔩(2|1)` has tensor rank at most `29`.
In the basis of matrix units the structure constants are integers, and an integer decomposition with `29` terms,
checked entry by entry, gives the bound. -/

namespace GeneralLinearLieSuperalgebras.R004423
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem cast_eq (a b c : Fin ((2 + 1) ^ 2)) :
    GeneralLinearLieSuperalgebras.tensor 2 1 ℂ a b c = ((GeneralLinearLieSuperalgebras.tensor 2 1 ℤ a b c : ℤ) : ℂ) := by
  have hU : ∀ x, GeneralLinearLieSuperalgebras.unit 2 1 ℂ x =
      (GeneralLinearLieSuperalgebras.unit 2 1 ℤ x).map (Int.castRingHom ℂ) := by
    intro x
    ext i j
    simp only [GeneralLinearLieSuperalgebras.unit, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  simp only [GeneralLinearLieSuperalgebras.tensor, hU, ← Matrix.map_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply]
  simp

/-- The left factors of the decomposition. -/
def leftZ : Fin 29 → Fin ((2 + 1) ^ 2) → ℤ := ![![0, 1, 0, 0, 0, 0, 0, -1, 0],
    ![1, 1, 1, 0, 0, 0, 1, -1, -1],
    ![-1, -1, 0, 0, 0, 0, 0, 1, 1],
    ![-1, -1, -1, 0, 0, 1, 0, 1, 1],
    ![1, 1, 0, 0, 0, -1, 0, -1, -1],
    ![0, 1, -1, 0, 0, -1, 0, -1, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![-1, 0, -1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0],
    ![1, -1, 0, -1, -1, -1, 1, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0, -1, 0, 0],
    ![0, 1, -1, 0, 0, 0, 0, -1, 0],
    ![1, 0, -1, 0, -1, 0, 0, -1, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 1, 1, 1, -1, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, -1]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 29 → Fin ((2 + 1) ^ 2) → ℤ := ![![0, 0, 1, -1, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![-1, 0, -1, 0, 0, 0, 0, 0, 1],
    ![-1, 0, -1, 1, 0, 0, -1, 0, 1],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 1, 1, 0, 0, -1],
    ![0, -1, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, -1, -1],
    ![1, 0, -1, 0, -1, 1, -1, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, -1, -1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, -1, -1, 0, -1, 1, -1, 1, 0],
    ![-1, 1, 1, -1, 1, -1, 0, 0, 0],
    ![0, -1, -1, 0, 1, 1, 0, -1, -1],
    ![1, 1, 1, 0, -1, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 1, 1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0]]

/-- The output factors of the decomposition. -/
def outZ : Fin 29 → Fin ((2 + 1) ^ 2) → ℤ := ![![0, -1, -1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, -1, 1],
    ![0, -1, 1, -1, -1, 1, 0, 1, -1],
    ![0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, -1, -1, 1, -1, 1, -1],
    ![0, 0, 0, 0, 0, 0, 1, -1, 0],
    ![-1, -1, -1, 0, 0, 0, -1, 1, -1],
    ![1, 1, 0, 0, 0, 0, 1, -1, 1],
    ![1, 1, 0, -1, -1, 0, 1, 0, 0],
    ![0, 0, -1, 1, 1, -1, -1, -1, 1],
    ![0, 0, 0, 0, -1, 1, 0, 0, -1],
    ![0, 1, -1, 0, 1, -1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 1, -1],
    ![0, -1, 0, 1, 0, -1, 0, 1, 0],
    ![0, 0, 0, 1, 0, -1, 0, 0, 0],
    ![-1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, -1, 0, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0, -1, 0, 0],
    ![1, -1, 0, 0, -1, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, -1, -1, 0, -1, 0, 0, 1, -1],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ a b c, GeneralLinearLieSuperalgebras.tensor 2 1 ℤ a b c = ∑ t, leftZ t a * rightZ t b * outZ t c := by
  decide +kernel

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.generalLinearLieSuperbracket 2 1 ℂ) ≤ 29 := by
  have e : OpenTanuki.bilinearRank (Catalogue.generalLinearLieSuperbracket 2 1 ℂ) =
      tensorRank (GeneralLinearLieSuperalgebras.tensor 2 1 ℂ) := algebraRank_structAlg _
  have hT : GeneralLinearLieSuperalgebras.tensor 2 1 ℂ =
      fun a b c => ((GeneralLinearLieSuperalgebras.tensor 2 1 ℤ a b c : ℤ) : ℂ) := by
    funext a b c
    exact cast_eq a b c
  rw [e, hT]
  exact tensorRank_le_of_int ℂ _ leftZ rightZ outZ decomp

end GeneralLinearLieSuperalgebras.R004423