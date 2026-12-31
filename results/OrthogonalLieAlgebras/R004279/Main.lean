import Catalogue.OrthogonalLieAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Analysis.Complex.Basic
import OpenTanuki.Bilinear.Quantities

/-! Border rank is at most tensor rank, so the following bound on the tensor rank bounds the border rank. Over the complex numbers, the bracket of `𝔰𝔬_5` has tensor rank at most `48`. In the basis `A_ij = E_ij - E_ji`,
`i < j`, the structure constants are integers, and an integer decomposition with `48` terms, checked entry by entry,
gives the bound. -/

namespace OrthogonalLieAlgebras.R004279
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem coord_apply {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) (k : Fin (5 * (5 - 1) / 2)) :
    OrthogonalLieAlgebras.coord 5 R M k = M (OrthogonalLieAlgebras.pair 5 k).1 (OrthogonalLieAlgebras.pair 5 k).2 :=
  rfl

theorem cast_eq (a b c : Fin (5 * (5 - 1) / 2)) :
    OrthogonalLieAlgebras.tensor 5 ℂ a b c = ((OrthogonalLieAlgebras.tensor 5 ℤ a b c : ℤ) : ℂ) := by
  have hA : ∀ k, OrthogonalLieAlgebras.basisMatrix 5 ℂ k =
      (OrthogonalLieAlgebras.basisMatrix 5 ℤ k).map (Int.castRingHom ℂ) := by
    intro k
    ext i j
    simp only [OrthogonalLieAlgebras.basisMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.single_apply]
    split_ifs <;> simp
  simp only [OrthogonalLieAlgebras.tensor, hA, ← Matrix.map_mul]
  rw [coord_apply, coord_apply]
  simp

/-- The left factors of the decomposition. -/
def leftZ : Fin 48 → Fin (5 * (5 - 1) / 2) → ℤ := ![![0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 1, 1, 1, 1, 0, -1],
    ![-1, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 1, 1, 1, 0, 0, -1],
    ![-1, 0, 0, 1, 0, -1, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, -1],
    ![-1, -1, -1, 0, 1, 1, 1, 0, 0, -1],
    ![-1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, -1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, -1, 0, 1, 1, 0, 1, 1, -1],
    ![0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, -1, 0, 0, 1, -1, 0],
    ![0, -1, 0, 0, 1, 0, 0, 0, 1, -1],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, -1, 0],
    ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 1, 0, -1, 0, -1, 0, -1, 1],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 1, -1, 1, 0, -1],
    ![1, 0, 1, 0, 0, 1, -1, 1, 0, 0],
    ![0, 1, 0, -1, -1, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, -1, 0, 1, 0, 0, 0],
    ![1, -1, 1, 1, -1, -1, 0, 0, -1, 1],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, -1, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, -1, 0],
    ![-1, -1, 1, 1, 1, 1, 1, 1, 0, -1],
    ![1, 1, 0, -1, -1, 0, -1, -1, 0, 1],
    ![0, 0, -1, 1, 0, 0, 0, 0, -1, 0],
    ![0, 1, 0, -1, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, -1, -1, -1, -1, -1, 0, 0, 1],
    ![0, -1, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 1, 0, -1],
    ![1, 0, 1, 0, 0, 0, 0, 0, -1, 0],
    ![0, -1, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 2, -1, 0, 1, 1, 1, 0, 1, -1]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 48 → Fin (5 * (5 - 1) / 2) → ℤ := ![![-1, 0, 0, -1, 0, 1, 0, 0, 0, 1],
    ![0, 1, 0, -1, 0, 1, 0, 0, 0, -1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1, -1, 0, 0, 1],
    ![0, 1, 0, -1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 1, 1, -1, 0, 0, 0],
    ![0, 1, -1, -1, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, -1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 1, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 1, 1, -1, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, -1, 0, -1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![1, -1, 0, 1, 1, -1, -1, 1, 0, 0],
    ![-1, 0, 0, -1, -1, 0, 1, -1, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![-1, 0, 0, 0, 1, -1, 0, 0, 1, 0],
    ![-1, 0, 0, 1, 1, -1, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 1, 0, 1, 0, -1],
    ![0, -1, 0, 0, 0, 0, -1, 0, 1, 0],
    ![0, -1, 0, 0, 0, 0, -1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    ![0, 0, -1, 0, 1, 1, -1, -1, 1, 0],
    ![1, 1, 0, 0, 0, 1, 1, 0, 1, -1],
    ![1, 1, 1, 0, 0, 1, 1, 0, 1, -1],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, -1],
    ![0, 0, 0, -1, -1, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
    ![-1, -1, 0, 0, -1, -1, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]

/-- The output factors of the decomposition. -/
def outZ : Fin 48 → Fin (5 * (5 - 1) / 2) → ℤ := ![![0, 0, -1, 0, 0, 1, 1, 1, 0, -1],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, -1, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 0, 0, 1, -1, 1],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 0, 0, -1],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 1, 0, -1],
    ![-1, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![-1, -1, -1, 0, -1, 0, 0, 1, 1, -1],
    ![1, 0, 1, 0, 1, 0, 0, -1, -1, 1],
    ![-1, 0, 1, -1, -1, 0, -1, -1, -1, 0],
    ![1, -1, -1, 1, 0, 0, 1, 1, 1, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 1, 1, 1, 1, -1],
    ![0, 0, 0, 1, 0, 1, 1, 1, 0, -1],
    ![0, 0, 1, 0, 0, 0, -1, -1, 0, 1],
    ![0, -1, 1, 0, 0, 0, 0, -1, 0, 1],
    ![0, 0, 0, 0, -1, 0, -1, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, -1, 1, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
    ![1, 0, 0, 1, 0, 1, 0, 0, 0, -1],
    ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ a b c, OrthogonalLieAlgebras.tensor 5 ℤ a b c = ∑ t, leftZ t a * rightZ t b * outZ t c := by
  decide +kernel

theorem rank_main  :
    OpenTanuki.bilinearRank (Catalogue.orthogonalLieBracket 5 ℂ) ≤ 48 := by
  have e : OpenTanuki.bilinearRank (Catalogue.orthogonalLieBracket 5 ℂ) =
      tensorRank (OrthogonalLieAlgebras.tensor 5 ℂ) := algebraRank_structAlg _
  have hT : OrthogonalLieAlgebras.tensor 5 ℂ = fun a b c => ((OrthogonalLieAlgebras.tensor 5 ℤ a b c : ℤ) : ℂ) := by
    funext a b c
    exact cast_eq a b c
  rw [e, hT]
  exact tensorRank_le_of_int ℂ _ leftZ rightZ outZ decomp

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.orthogonalLieBracket 5 ℂ) ≤ 48 := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans ((rank_main ))

end OrthogonalLieAlgebras.R004279