import Mathlib.Basic.Complex.Basic
import Catalogue.FiliformLieAlgebrasM1
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace FiliformLieAlgebrasM1.R004499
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


theorem main (k : ℕ) (h_k : 3 ≤ k) :
    (2 * k - 2) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.FiliformLieAlgebrasM1.basis k ℂ) (Catalogue.FiliformLieAlgebrasM1.basis k ℂ) (Catalogue.FiliformLieAlgebrasM1.basis k ℂ) (Catalogue.filiformLieBracketM1 k ℂ)) := by
  rw [Catalogue.filiformLieBracketM1, FiliformLieAlgebrasM1.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact priv_le (FiliformLieAlgebrasM1.tensor k ℂ) (d := 2 * k - 2)
    (fun a => ⟨a + 2, by omega⟩) (fun _ => ⟨0, by omega⟩) (fun a => ⟨a + 1, by omega⟩)
    (fun a b hab => by
      have : ¬ ((b : ℕ) + 2 + 1 = a + 1 + 1 + 1) := fun h => hab (Fin.ext (by omega))
      simp only [FiliformLieAlgebrasM1.tensor, FiliformLieAlgebrasM1.listed]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp)
    (fun a => by
      have := a.isLt
      simp only [FiliformLieAlgebrasM1.tensor, FiliformLieAlgebrasM1.listed, true_and, and_true]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp)

end FiliformLieAlgebrasM1.R004499