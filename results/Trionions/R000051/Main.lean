import Catalogue.Trionions
import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank

/-! Over every field of characteristic `2`, trionion multiplication has tensor rank `5`. In
characteristic `2` the products `U^2 = -6`, `V^2 = -2`, `UV = -2U`, and `VU = 2U` vanish, so the
trionions have the structure constants of `F[x, y]/(x, y)^2`, a local algebra of dimension `3`
whose rank is at least `2 · 3 - 1 = 5` by the Alder-Strassen bound. Five products suffice:
`ad`, `(a + b)(d + e)`, `be`, `(a + c)(d + f)`, and `cf`. -/

namespace Trionions.R000051
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of the trionions in characteristic `2`, and of `F[x, y]/(x, y)^2`. -/
def table : Tensor 3 3 3 ℤ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]]

set_option maxHeartbeats 4000000 in
/-- In characteristic `2` the structure constants of the trionions are the images of `table`. -/
theorem tensor_cast (R : Type) [Field R] [CharP R 2] (a b c : Fin 3) :
    Trionions.tensor R a b c = (table a b c : R) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have h6 : (6 : R) = 0 := by
    rw [show (6 : R) = 2 * 3 by norm_num, h2, zero_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Trionions.tensor, Hypercomplex.tensorOfBilin, Trionions.product, table, h2, h6]

/-- Reindexing all three modes along an equality of sizes keeps the tensor rank. -/
theorem tensorRank_cast {F : Type} [Field F] {m m' : ℕ} (h : m = m') (T : Tensor m m m F) :
    tensorRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' F) = tensorRank T := by
  subst h
  rfl

theorem length_two_one : (totalDegreeMonomials 2 1).length = 3 := by decide

/-- The structure constants of `F[x, y]/(x, y)^2` in its monomial basis `1, y, x` are `table`. -/
theorem td_table : ∀ a b c : Fin 3,
    ((totalDegreeMonomials 2 1)[Fin.cast length_two_one.symm a] +
        (totalDegreeMonomials 2 1)[Fin.cast length_two_one.symm b] =
        (totalDegreeMonomials 2 1)[Fin.cast length_two_one.symm c] ↔ table a b c = 1) ∧
      (table a b c = 0 ∨ table a b c = 1) := by
  decide

theorem td_cast (R : Type) [Field R] (a b c : Fin 3) :
    TotalDegreeTruncatedPolynomialAlgebras.tensor 2 1 R (Fin.cast length_two_one.symm a)
      (Fin.cast length_two_one.symm b) (Fin.cast length_two_one.symm c) = (table a b c : R) := by
  obtain ⟨h1, h2⟩ := td_table a b c
  unfold TotalDegreeTruncatedPolynomialAlgebras.tensor
  split_ifs with he
  · rw [h1.mp he]; simp
  · rcases h2 with h | h
    · rw [h]; simp
    · exact absurd (h1.mpr h) he

theorem main (R : Type) [Field R] [CharP R 2] :
    OpenTanuki.bilinearRank (Catalogue.trionionMultiplication R) = 5 := by
  have hT : Trionions.tensor R = fun a b c => (table a b c : R) := by
    funext a b c; exact tensor_cast R a b c
  rw [show OpenTanuki.bilinearRank (Catalogue.trionionMultiplication R) =
    tensorRank (Trionions.tensor R) from algebraRank_structAlg _, hT]
  apply le_antisymm
  · refine tensorRank_le_of_int R table
      ![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![1, 0, 1], ![0, 0, 1]]
      ![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![1, 0, 1], ![0, 0, 1]]
      ![![1, -1, -1], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]] ?_
    decide
  · let := Algebra.ofModule (R := R) (A := TotalDegreeTruncatedPolynomialAlgebras 2 1 R)
      smul_mul_assoc mul_smul_comm
    have : IsLocalRing (TotalDegreeTruncatedPolynomialAlgebras 2 1 R) :=
      TotalDegreeTruncatedPolynomialAlgebras.isLocal 2 1 R
    have h := algebraRank_alderStrassen_local R (TotalDegreeTruncatedPolynomialAlgebras 2 1 R)
    rw [finrank_eq_of_basis (TotalDegreeTruncatedPolynomialAlgebras.basis 2 1 R)] at h
    have h5 : 5 = 2 * (totalDegreeMonomials 2 1).length - 1 := by rw [length_two_one]
    have h' : 5 ≤ tensorRank (TotalDegreeTruncatedPolynomialAlgebras.tensor 2 1 R) :=
      le_of_le_of_eq (h5 ▸ h) (algebraRank_structAlg _)
    rw [← tensorRank_cast length_two_one] at h'
    have hTD : (fun a b c => TotalDegreeTruncatedPolynomialAlgebras.tensor 2 1 R
        (Fin.cast length_two_one.symm a) (Fin.cast length_two_one.symm b)
        (Fin.cast length_two_one.symm c) : Tensor 3 3 3 R) = fun a b c => (table a b c : R) := by
      funext a b c; exact td_cast R a b c
    rw [hTD] at h'
    exact h'

end Trionions.R000051