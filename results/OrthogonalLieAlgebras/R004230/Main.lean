import Catalogue.OrthogonalLieAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Tensor.AdditivityFive
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, the bracket of `𝔰𝔬_4` has tensor rank `10`. In the basis
`A_01 ± A_23`, `A_02 ∓ A_13`, `A_03 ± A_12` the bracket splits into two commuting copies of `𝔰𝔬_3`, so the
structure tensor is carried by integer matrices to the direct sum of two tensors of `𝔰𝔬_3` (scaled by `4`), and
back up to the factor `8`. Each `𝔰𝔬_3` tensor has rank `5`: five products suffice, and a Koszul flattening bounds
its border rank by `5`. The rank is additive on a direct sum when one summand has rank at most five, so the
rank of the direct sum is `10`, and the change of basis preserves the rank. -/

namespace OrthogonalLieAlgebras.R004230
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The structure constants of `𝔰𝔬_4` in the basis `A_ij`, `i < j`. -/
def T4 : Tensor 6 6 6 ℤ := ![![![0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0]], ![![0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0]], ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]]

theorem T4_eq : ∀ a b c, OrthogonalLieAlgebras.tensor 4 ℤ a b c = T4 a b c := by
  decide +kernel

theorem coord_apply {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (k : Fin (4 * (4 - 1) / 2)) :
    OrthogonalLieAlgebras.coord 4 R M k = M (OrthogonalLieAlgebras.pair 4 k).1 (OrthogonalLieAlgebras.pair 4 k).2 :=
  rfl

theorem cast4 (a b c : Fin (4 * (4 - 1) / 2)) :
    OrthogonalLieAlgebras.tensor 4 ℂ a b c = ((OrthogonalLieAlgebras.tensor 4 ℤ a b c : ℤ) : ℂ) := by
  have hA : ∀ k, OrthogonalLieAlgebras.basisMatrix 4 ℂ k =
      (OrthogonalLieAlgebras.basisMatrix 4 ℤ k).map (Int.castRingHom ℂ) := by
    intro k
    ext i j
    simp only [OrthogonalLieAlgebras.basisMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.single_apply]
    split_ifs <;> simp
  simp only [OrthogonalLieAlgebras.tensor, hA, ← Matrix.map_mul]
  rw [coord_apply, coord_apply]
  simp

theorem directSum_cast {m n k m' n' k' : ℕ} (T : Tensor m n k ℤ) (T' : Tensor m' n' k' ℤ) :
    (fun i j o => ((T.directSum T' i j o : ℤ) : ℂ)) =
      Tensor.directSum (fun i j o => ((T i j o : ℤ) : ℂ)) (fun i j o => ((T' i j o : ℤ) : ℂ)) := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.directSum]

theorem transform_cast {m n k m' n' k' : ℕ} (T : Tensor m n k ℤ) (P : Matrix (Fin m') (Fin m) ℤ)
    (Q : Matrix (Fin n') (Fin n) ℤ) (S : Matrix (Fin k') (Fin k) ℤ) :
    Tensor.transform (fun i j o => ((T i j o : ℤ) : ℂ)) (P.map (Int.cast)) (Q.map Int.cast)
        (S.map Int.cast) = fun i j o => ((T.transform P Q S i j o : ℤ) : ℂ) := by
  funext i j o
  simp [Tensor.transform_apply, Matrix.map_apply]

/-- Scaling the tensor by `8` does not raise the rank of the original. -/
theorem rank_le_of_eight {m n k : ℕ} (T : Tensor m n k ℂ) :
    tensorRank T ≤ tensorRank (fun i j o => 8 * T i j o) := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank (fun i j o => 8 * T i j o)
  exact tensorRank_le
    { a := d.a
      b := d.b
      c := fun t o => d.c t o / 8
      coefficients := fun i j o => by
        have h := d.coefficients i j o
        rw [show T i j o = (8 * T i j o) / 8 by ring, h, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring }

/-- The change to the basis adapted to `𝔰𝔬_4 = 𝔰𝔬_3 ⊕ 𝔰𝔬_3`. -/
def P : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 1; 0, 1, 0, 0, -1, 0; 0, 0, 1, 1, 0, 0; 1, 0, 0, 0, 0, -1; 0, 1, 0, 0, 1, 0; 0, 0, 1, -1, 0, 0]

/-- Twice the inverse transpose of `P`. -/
def S : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 1; 0, 1, 0, 0, -1, 0; 0, 0, 1, 1, 0, 0; 1, 0, 0, 0, 0, -1; 0, 1, 0, 0, 1, 0; 0, 0, 1, -1, 0, 0]

/-- The bracket of one `𝔰𝔬_3` summand, scaled by `4`. -/
def CL : Tensor 3 3 3 ℤ := ![![![0, 0, 0], ![0, 0, -4], ![0, 4, 0]], ![![0, 0, 4], ![0, 0, 0], ![-4, 0, 0]], ![![0, -4, 0], ![4, 0, 0], ![0, 0, 0]]]

/-- A decomposition of `CL` with five terms. -/
def aL : Fin 5 → Fin 3 → ℤ := ![![0, -1, 0], ![0, 0, 1], ![-1, 0, -1], ![-1, 1, -1], ![-1, 0, 0]]
def bL : Fin 5 → Fin 3 → ℤ := ![![-1, 0, 0], ![-1, 1, -1], ![0, 1, -1], ![0, 0, -1], ![0, 1, 0]]
def cL : Fin 5 → Fin 3 → ℤ := ![![0, 0, 4], ![0, 4, 0], ![-4, 4, 0], ![4, 0, 0], ![4, -4, 4]]

theorem decL : ∀ i j o, CL i j o = ∑ t, aL t i * bL t j * cL t o := by
  decide +kernel

def rowsL : Fin 9 → Fin 3 × Fin 3 := ![(2, 1), (1, 2), (0, 1), (1, 0), (1, 1), (0, 2), (0, 0), (2, 2), (2, 0)]
def colsL : Fin 9 → (Fin 3 × Fin 3) × Fin 3 := ![((0, 1), 2), ((0, 1), 0), ((0, 2), 0), ((1, 2), 2), ((1, 2), 0), ((0, 1), 1), ((0, 2), 1), ((0, 2), 2), ((1, 2), 1)]
def invL : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 0, -65536, 0, -65536, 65536, 0], ![0, 0, 0, 0, 0, 131072, 0, 0, 0], ![0, 0, -131072, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 131072], ![0, 0, 0, 0, -65536, 0, 65536, -65536, 0], ![0, 131072, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -65536, 0, 65536, 65536, 0], ![-131072, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 131072, 0, 0, 0, 0, 0]]

theorem kosL : ∀ x y, ∑ z, koszulRestrictedEntry CL ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (rowsL x) (colsL z) * invL z y = if x = y then (-524288 : ℤ) else 0 := by
  decide +kernel

theorem rankL : tensorRank (fun i j o => ((CL i j o : ℤ) : ℂ)) = 5 := by
  have hup := tensorRank_le_of_int ℂ CL aL bL cL decL
  have hlow := le_borderRank_of_int_koszul ℂ CL ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] rowsL colsL
    invL (-524288) kosL (by norm_num)
  have hb := borderRank_le_tensorRank (fun i j o => ((CL i j o : ℤ) : ℂ))
  change 9 ≤ 2 * _ at hlow
  omega

/-- The bracket of one `𝔰𝔬_3` summand, scaled by `4`. -/
def CR : Tensor 3 3 3 ℤ := ![![![0, 0, 0], ![0, 0, 4], ![0, -4, 0]], ![![0, 0, -4], ![0, 0, 0], ![4, 0, 0]], ![![0, 4, 0], ![-4, 0, 0], ![0, 0, 0]]]

/-- A decomposition of `CR` with five terms. -/
def aR : Fin 5 → Fin 3 → ℤ := ![![0, -1, 0], ![0, 0, 1], ![-1, 0, -1], ![-1, 1, -1], ![1, 0, 0]]
def bR : Fin 5 → Fin 3 → ℤ := ![![-1, 0, 0], ![-1, 1, -1], ![0, 1, -1], ![0, 0, -1], ![0, 1, 0]]
def cR : Fin 5 → Fin 3 → ℤ := ![![0, 0, -4], ![0, -4, 0], ![4, -4, 0], ![-4, 0, 0], ![4, -4, 4]]

theorem decR : ∀ i j o, CR i j o = ∑ t, aR t i * bR t j * cR t o := by
  decide +kernel

def rowsR : Fin 9 → Fin 3 × Fin 3 := ![(2, 1), (1, 2), (0, 1), (1, 0), (1, 1), (0, 2), (0, 0), (2, 2), (2, 0)]
def colsR : Fin 9 → (Fin 3 × Fin 3) × Fin 3 := ![((0, 1), 2), ((0, 1), 0), ((0, 2), 0), ((1, 2), 2), ((1, 2), 0), ((0, 1), 1), ((0, 2), 1), ((0, 2), 2), ((1, 2), 1)]
def invR : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 0, -65536, 0, -65536, 65536, 0], ![0, 0, 0, 0, 0, 131072, 0, 0, 0], ![0, 0, -131072, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 131072], ![0, 0, 0, 0, -65536, 0, 65536, -65536, 0], ![0, 131072, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -65536, 0, 65536, 65536, 0], ![-131072, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 131072, 0, 0, 0, 0, 0]]

theorem kosR : ∀ x y, ∑ z, koszulRestrictedEntry CR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (rowsR x) (colsR z) * invR z y = if x = y then (524288 : ℤ) else 0 := by
  decide +kernel

theorem rankR : tensorRank (fun i j o => ((CR i j o : ℤ) : ℂ)) = 5 := by
  have hup := tensorRank_le_of_int ℂ CR aR bR cR decR
  have hlow := le_borderRank_of_int_koszul ℂ CR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] rowsR colsR
    invR (524288) kosR (by norm_num)
  have hb := borderRank_le_tensorRank (fun i j o => ((CR i j o : ℤ) : ℂ))
  change 9 ≤ 2 * _ at hlow
  omega

theorem split : ∀ a b c, T4.transform P P S a b c = (CL.directSum CR) a b c := by
  decide +kernel

theorem back : ∀ a b c, (CL.directSum CR).transform P.transpose P.transpose S.transpose a b c = 8 * T4 a b c := by
  decide +kernel

theorem rank_T4 : tensorRank (fun a b c => ((T4 a b c : ℤ) : ℂ)) = 10 := by
  have hds : tensorRank (Tensor.directSum (fun i j o => ((CL i j o : ℤ) : ℂ)) (fun i j o => ((CR i j o : ℤ) : ℂ))) = 10 := by
    rw [tensorRank_directSum_of_min_le_five _ _ (by rw [rankL]; omega), rankL, rankR]
  refine le_antisymm ?_ ?_
  · have h1 := rank_le_of_eight (fun a b c => ((T4 a b c : ℤ) : ℂ))
    have h2 := tensorRank_transform_le (fun i j o => (((CL.directSum CR) i j o : ℤ) : ℂ))
      (P.transpose.map Int.cast) (P.transpose.map Int.cast) (S.transpose.map Int.cast)
    rw [transform_cast] at h2
    have e1 : (fun a b c => 8 * ((T4 a b c : ℤ) : ℂ)) =
        fun i j o => (((CL.directSum CR).transform P.transpose P.transpose S.transpose i j o : ℤ) : ℂ) := by
      funext i j o
      rw [back]
      push_cast
      ring
    rw [e1] at h1
    rw [directSum_cast, hds] at h2
    omega
  · have h1 := tensorRank_transform_le (fun a b c => ((T4 a b c : ℤ) : ℂ))
      (P.map Int.cast) (P.map Int.cast) (S.map Int.cast)
    rw [transform_cast] at h1
    have e1 : (fun i j o => ((T4.transform P P S i j o : ℤ) : ℂ)) =
        fun i j o => (((CL.directSum CR) i j o : ℤ) : ℂ) := by
      funext i j o
      rw [split]
    rw [e1, directSum_cast, hds] at h1
    exact h1

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.orthogonalLieBracket 4 ℂ) = 10 := by
  have e : OpenTanuki.bilinearRank (Catalogue.orthogonalLieBracket 4 ℂ) =
      tensorRank (OrthogonalLieAlgebras.tensor 4 ℂ) := algebraRank_structAlg _
  have hT : OrthogonalLieAlgebras.tensor 4 ℂ = fun a b c => ((T4 a b c : ℤ) : ℂ) := by
    funext a b c
    rw [cast4, T4_eq]
  rw [e, hT]
  exact rank_T4

end OrthogonalLieAlgebras.R004230