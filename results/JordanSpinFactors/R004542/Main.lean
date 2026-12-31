import Mathlib.Basic.Real.Basic
import Catalogue.JordanSpinFactors
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.IntTables

namespace JordanSpinFactors.R004542
open OpenTanuki Catalogue

/-- Outputs with private monomials give a lower bound. -/
theorem priv_le {F : Type} [Field F] {m n k : ℕ} (T : Tensor m n k F) {d : ℕ} (s : Fin d → Fin k)
    (i : Fin d → Fin m) (j : Fin d → Fin n) (hz : ∀ a b, a ≠ b → T (i a) (j a) (s b) = 0)
    (hnz : ∀ a, T (i a) (j a) (s a) ≠ 0) : d ≤ StraightLine.totalComplexity T.bilinearPolynomial :=
  T.le_totalComplexity_of_linearIndependent s (T.linearIndependent_bilinearPolynomial s i j hz hnz)

/-- Counting variables: `p` first and `q` second variables occur, and every nonzero coefficient
lies in an output of `O`. -/
theorem count_le {R : Type} [CommRing R] {m n k : ℕ} (T : Tensor m n k R) (p q : ℕ)
    (u : Fin p ↪ Fin m) (v : Fin q ↪ Fin n) (O : Finset (Fin k))
    (hu : ∀ a, ∃ j o, T (u a) j o ≠ 0) (hv : ∀ b, ∃ i o, T i (v b) o ≠ 0)
    (hO : ∀ i j o, T i j o ≠ 0 → o ∈ O) :
    p + q ≤ O.card + StraightLine.totalComplexity T.bilinearPolynomial := by
  classical
  have h := T.card_add_card_le_card_add_totalComplexity
  have h1 : p ≤ (Finset.univ.filter fun i => ∃ j o, T i j o ≠ 0).card := by
    calc p = (Finset.univ.map u).card := by simp
      _ ≤ _ := Finset.card_le_card fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
        simpa using hu a
  have h2 : q ≤ (Finset.univ.filter fun j => ∃ i o, T i j o ≠ 0).card := by
    calc q = (Finset.univ.map v).card := by simp
      _ ≤ _ := Finset.card_le_card fun x hx => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hx
        simpa using hv b
  have h3 : (Finset.univ.filter fun o => ∃ i j, T i j o ≠ 0).card ≤ O.card :=
    Finset.card_le_card fun o ho => by
      obtain ⟨i, j, hij⟩ := (Finset.mem_filter.mp ho).2
      exact hO i j o hij
  omega


theorem main (m : ℕ) (h_m : 2 ≤ m) :
    (m + 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.JordanSpinFactors.basis m ℝ) (Catalogue.JordanSpinFactors.basis m ℝ) (Catalogue.JordanSpinFactors.basis m ℝ) (Catalogue.jordanSpinFactorProduct m ℝ)) := by
  have _hm := h_m
  rw [Catalogue.jordanSpinFactorProduct, JordanSpinFactors.basis, coordinatePolynomialsIn_mul,
    StructAlg.structureTensor_basis]
  have h := priv_le (Tensor.spinFactor ℝ m) (d := m + 1) id (fun _ => 0) id
    (fun a b hab => ?_) (fun a => ?_)
  · exact h
  · simp only [Tensor.spinFactor, id]
    by_cases hb : (b : ℕ) = 0
    · have ha : (0 : Fin (m + 1)) ≠ a := by
        intro h0; apply hab; rw [← h0]; exact Fin.ext hb.symm
      simp [hb, ha]
    · have h1 : ¬ (a = b) := hab
      have hb' : (0 : Fin (m + 1)) ≠ b := fun h => hb (by rw [← h]; rfl)
      simp [hb, h1, hb']
  · by_cases ha : (a : ℕ) = 0
    · have : a = 0 := Fin.ext ha
      simp [Tensor.spinFactor, this]
    · simp [Tensor.spinFactor, ha]

end JordanSpinFactors.R004542