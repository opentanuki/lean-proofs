import Mathlib.Basic.Complex.Basic
import Catalogue.HeisenbergLieAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace HeisenbergLieAlgebras.R004442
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


theorem main (m : ℕ) :
    (2 * m) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.HeisenbergLieAlgebras.basis m ℂ) (Catalogue.HeisenbergLieAlgebras.basis m ℂ) (Catalogue.HeisenbergLieAlgebras.basis m ℂ) (Catalogue.heisenbergLieBracket m ℂ)) := by
  rw [Catalogue.heisenbergLieBracket, HeisenbergLieAlgebras.basis, coordinatePolynomialsIn_mul,
    StructAlg.structureTensor_basis]
  have h := count_le (HeisenbergLieAlgebras.tensor m ℂ) (2 * m) (2 * m) Fin.castSuccEmb
    Fin.castSuccEmb {Fin.last _} (fun a => ?_) (fun b => ?_) (fun i j o hij => ?_)
  · simp only [Finset.card_singleton] at h
    omega
  · by_cases ha : (a : ℕ) < m
    · refine ⟨⟨a + m, by omega⟩, Fin.last _, ?_⟩
      simp [HeisenbergLieAlgebras.tensor, ha]
    · refine ⟨⟨a - m, by omega⟩, Fin.last _, ?_⟩
      have h1 : (a : ℕ) - m < m := by omega
      have h2 : (a : ℕ) = a - m + m := by omega
      simp [HeisenbergLieAlgebras.tensor, ha, h1, ← h2]
  · by_cases hb : (b : ℕ) < m
    · refine ⟨⟨b + m, by omega⟩, Fin.last _, ?_⟩
      have h1 : ¬ (b : ℕ) + m < m := by omega
      simp [HeisenbergLieAlgebras.tensor, hb, h1]
    · refine ⟨⟨b - m, by omega⟩, Fin.last _, ?_⟩
      have h1 : (b : ℕ) - m < m := by omega
      have h2 : (b : ℕ) = b - m + m := by omega
      simp [HeisenbergLieAlgebras.tensor, h1, ← h2]
  · simp only [HeisenbergLieAlgebras.tensor] at hij
    rw [Finset.mem_singleton]
    split_ifs at hij with h1 h2
    · exact Fin.ext (by simp [h1.1])
    · exact Fin.ext (by simp [h2.1])
    · exact absurd rfl hij

end HeisenbergLieAlgebras.R004442