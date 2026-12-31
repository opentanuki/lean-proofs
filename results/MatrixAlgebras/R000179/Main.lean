import Mathlib.Basic.Complex.Basic
import Catalogue.Maps.ToeplitzPlusHankelMatrixVectorProduct
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace MatrixAlgebras.R000179
open OpenTanuki Catalogue

theorem th_entry (n : ℕ) (hn : 2 ≤ n) (p : Fin (4 * n - 4)) (j o : Fin n) :
    Catalogue.toeplitzPlusHankelMatrixVectorProduct ℂ n hn (Pi.single p 1) (Pi.single j 1) o =
      (Pi.single p (1 : ℂ) : Fin (4 * n - 4) → ℂ) ⟨o + (n - 1) - j, by omega⟩ +
        if _h : 2 ≤ (o : ℕ) + j then (Pi.single p (1 : ℂ) : Fin (4 * n - 4) → ℂ)
          ⟨2 * n - 3 + o + j, by omega⟩ else 0 := by
  simp only [Catalogue.toeplitzPlusHankelMatrixVectorProduct, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

theorem main (n : ℕ) (hn : 2 ≤ n) :
    (4 * n - 4) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.toeplitzPlusHankelMatrixVectorProduct ℂ n hn)) := by
  have h := add_le_totalComplexity_coordinatePolynomials
    (Catalogue.toeplitzPlusHankelMatrixVectorProduct ℂ n hn) (fun p => ?_) (fun j => ?_)
  · omega
  · by_cases hp : (p : ℕ) < 2 * n - 1
    · by_cases hp' : (p : ℕ) ≤ n - 1
      · refine ⟨⟨n - 1 - p, by omega⟩, ⟨0, by omega⟩, ?_⟩
        rw [th_entry]
        have e1 : (⟨(0 : ℕ) + (n - 1) - (n - 1 - p), by omega⟩ : Fin (4 * n - 4)) = p :=
          Fin.ext (by simp; omega)
        simp only [Fin.val_mk] at e1 ⊢
        rw [e1, Pi.single_eq_same]
        split_ifs with h2
        · rw [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
          simp
        · simp
      · refine ⟨⟨0, by omega⟩, ⟨p - (n - 1), by omega⟩, ?_⟩
        rw [th_entry]
        have e1 : (⟨(p : ℕ) - (n - 1) + (n - 1) - 0, by omega⟩ : Fin (4 * n - 4)) = p :=
          Fin.ext (by simp; omega)
        simp only [Fin.val_mk] at e1 ⊢
        rw [e1, Pi.single_eq_same]
        split_ifs with h2
        · rw [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
          simp
        · simp
    · refine ⟨⟨(p : ℕ) + 3 - 2 * n - min (n - 1) ((p : ℕ) + 3 - 2 * n), by omega⟩,
        ⟨min (n - 1) ((p : ℕ) + 3 - 2 * n), by omega⟩, ?_⟩
      rw [th_entry]
      simp only [Fin.val_mk]
      rw [dite_eq_left (by omega)]
      have e2 : (⟨2 * n - 3 + min (n - 1) ((p : ℕ) + 3 - 2 * n) + ((p : ℕ) + 3 - 2 * n -
          min (n - 1) ((p : ℕ) + 3 - 2 * n)), by omega⟩ : Fin (4 * n - 4)) = p :=
        Fin.ext (by simp; omega)
      rw [e2, Pi.single_eq_same,
        Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      simp
  · refine ⟨⟨n - 1 - j, by omega⟩, ⟨0, by omega⟩, ?_⟩
    rw [th_entry]
    have e1 : (⟨(0 : ℕ) + (n - 1) - j, by omega⟩ : Fin (4 * n - 4)) = ⟨n - 1 - j, by omega⟩ :=
      Fin.ext (by simp)
    simp only [Fin.val_mk] at e1 ⊢
    rw [e1, Pi.single_eq_same]
    split_ifs with h2
    · rw [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      simp
    · simp

end MatrixAlgebras.R000179