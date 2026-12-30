import Catalogue.NullFiliformZinbielAlgebras
import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Tensor.FieldChange
import OpenTanuki.Tensor.Transform
import OpenTanuki.Algebra.LocalRank
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Zinbiel algebra `Z^4_1`, where
`e_i e_j = binom(i + j - 1, j) e_{i+j}`, has tensor rank `5`. Rescaling `e_i` by `(i - 1)!` in the
first factor, by `i!` in the second, and by `1/i!` in the product turns the products into those of
`ℂ[t]/(t^3)` up to the factor `6`, so the rank is at least that of `ℂ[t]/(t^3)`, which is
`2 · 3 - 1 = 5` by the Alder-Strassen bound for local algebras. Evaluation at `0, 1, -1, 2` and
the leading coefficients give five products. -/

namespace NullFiliformZinbielAlgebras.R004847
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `ℂ[t]/(t^3)` in the basis `1, t, t^2`. -/
def table : Tensor 3 3 3 ℤ := fun a b c => if (a : ℕ) + b = c then 1 else 0

/-- Reindexing all three modes along an equality of sizes keeps the tensor rank. -/
theorem tensorRank_cast {F : Type} [Field F] {m m' : ℕ} (h : m = m') (T : Tensor m m m F) :
    tensorRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' F) = tensorRank T := by
  subst h
  rfl

theorem length_one_two : (totalDegreeMonomials 1 2).length = 3 := by decide

theorem td_table : ∀ a b c : Fin 3,
    ((totalDegreeMonomials 1 2)[Fin.cast length_one_two.symm a] +
        (totalDegreeMonomials 1 2)[Fin.cast length_one_two.symm b] =
        (totalDegreeMonomials 1 2)[Fin.cast length_one_two.symm c] ↔ table a b c = 1) ∧
      (table a b c = 0 ∨ table a b c = 1) := by
  decide

theorem td_cast (a b c : Fin 3) :
    TotalDegreeTruncatedPolynomialAlgebras.tensor 1 2 ℂ (Fin.cast length_one_two.symm a)
      (Fin.cast length_one_two.symm b) (Fin.cast length_one_two.symm c) = (table a b c : ℂ) := by
  obtain ⟨h1, h2⟩ := td_table a b c
  unfold TotalDegreeTruncatedPolynomialAlgebras.tensor
  split_ifs with he
  · rw [h1.mp he]; simp
  · rcases h2 with h | h
    · rw [h]; simp
    · exact absurd (h1.mpr h) he

/-- The rescaling and restriction that turn `Z^4_1` into `6` times `ℂ[t]/(t^3)`. -/
def P : Matrix (Fin 3) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, 0]
def Q : Matrix (Fin 3) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 6, 0]
def S : Matrix (Fin 3) (Fin 4) ℤ := !![0, 6, 0, 0; 0, 0, 3, 0; 0, 0, 0, 1]

theorem transform_eq : ∀ a b c : Fin 3,
    (NullFiliformZinbielAlgebras.tensor 4 ℤ).transform P Q S a b c = ((6 : ℤ) • table) a b c := by
  decide +kernel

theorem cast_transform {m n k m' n' k' : ℕ} (T : Tensor m n k ℤ) (P : Matrix (Fin m') (Fin m) ℤ)
    (Q : Matrix (Fin n') (Fin n) ℤ) (S : Matrix (Fin k') (Fin k) ℤ) :
    Tensor.transform (fun i j o => (T i j o : ℂ)) (P.map (Int.castRingHom ℂ))
        (Q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) =
      fun i j o => ((T.transform P Q S i j o : ℤ) : ℂ) := by
  funext i j o
  simp [Tensor.transform_apply, Int.cast_sum, Int.cast_mul]

theorem zinbiel_cast :
    NullFiliformZinbielAlgebras.tensor 4 ℂ = fun a b c => (NullFiliformZinbielAlgebras.tensor 4 ℤ a b c : ℂ) := by
  funext a b c
  simp only [NullFiliformZinbielAlgebras.tensor]
  split_ifs <;> simp

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.nullFiliformZinbielMultiplication 4 ℂ) = 5 := by
  rw [show OpenTanuki.bilinearRank (Catalogue.nullFiliformZinbielMultiplication 4 ℂ) =
    tensorRank (NullFiliformZinbielAlgebras.tensor 4 ℂ) from algebraRank_structAlg _, zinbiel_cast]
  apply le_antisymm
  · have h := tensorRank_le_of_int ℂ ((36 : ℤ) • NullFiliformZinbielAlgebras.tensor 4 ℤ)
      ![![1, 0, 0, 0], ![2, 2, 1, 0], ![2, -2, 1, 0], ![1, 2, 2, 0], ![0, 0, 1, 0]]
      ![![1, 0, 0, 0], ![6, 3, 1, 0], ![6, -3, 1, 0], ![3, 3, 2, 0], ![0, 0, 1, 0]]
      ![![0, 36, -36, -216], ![0, 0, 6, 9], ![0, 0, -2, 9], ![0, 0, -4, 0], ![0, 0, 12, -18]]
      (by decide +kernel)
    rwa [tensorRank_intCast_smul ℂ (by norm_num)] at h
  · let := Algebra.ofModule (R := ℂ) (A := TotalDegreeTruncatedPolynomialAlgebras 1 2 ℂ)
      smul_mul_assoc mul_smul_comm
    have : IsLocalRing (TotalDegreeTruncatedPolynomialAlgebras 1 2 ℂ) :=
      TotalDegreeTruncatedPolynomialAlgebras.isLocal 1 2 ℂ
    have h := algebraRank_alderStrassen_local ℂ (TotalDegreeTruncatedPolynomialAlgebras 1 2 ℂ)
    rw [finrank_eq_of_basis (TotalDegreeTruncatedPolynomialAlgebras.basis 1 2 ℂ)] at h
    have h5 : 5 = 2 * (totalDegreeMonomials 1 2).length - 1 := by rw [length_one_two]
    have h' : 5 ≤ tensorRank (TotalDegreeTruncatedPolynomialAlgebras.tensor 1 2 ℂ) :=
      le_of_le_of_eq (h5 ▸ h) (algebraRank_structAlg _)
    rw [← tensorRank_cast length_one_two] at h'
    have hTD : (fun a b c => TotalDegreeTruncatedPolynomialAlgebras.tensor 1 2 ℂ
        (Fin.cast length_one_two.symm a) (Fin.cast length_one_two.symm b)
        (Fin.cast length_one_two.symm c) : Tensor 3 3 3 ℂ) = fun a b c => (table a b c : ℂ) := by
      funext a b c; exact td_cast a b c
    rw [hTD, ← tensorRank_intCast_smul ℂ (d := 6) (by norm_num)] at h'
    have h6 : (fun a b c => (((6 : ℤ) • table) a b c : ℂ)) =
        Tensor.transform (fun i j o => (NullFiliformZinbielAlgebras.tensor 4 ℤ i j o : ℂ))
          (P.map (Int.castRingHom ℂ)) (Q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) := by
      rw [cast_transform]
      funext a b c
      rw [transform_eq]
    rw [h6] at h'
    exact h'.trans (tensorRank_transform_le _ _ _ _)

end NullFiliformZinbielAlgebras.R004847