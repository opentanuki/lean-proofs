import Mathlib.Basic.Complex.Basic
import Catalogue.KantorDoublesGrassmannPoisson
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace KantorDoublesGrassmannPoisson.R004433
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


theorem kantor_zero_row (n : ℕ) (a b : Fin (2 ^ (n + 1))) :
    KantorDoublesGrassmannPoisson.tensor n ℂ ⟨0, Nat.two_pow_pos _⟩ a b =
      if a = b then 1 else 0 := by
  have h0 : (0 : ℕ) < 2 ^ n := Nat.two_pow_pos n
  simp only [KantorDoublesGrassmannPoisson.tensor, KantorDoublesGrassmannPoisson.grassmannCoeff,
    Nat.zero_and, Nat.zero_or, Nat.zero_testBit, Bool.false_eq_true, false_and, and_false,
    Finset.filter_false, Finset.card_empty, pow_zero, true_and, h0]
  by_cases ha : (a : ℕ) < 2 ^ n
  · by_cases hb : (b : ℕ) < 2 ^ n
    · simp [ha, hb, Fin.ext_iff]
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      simp [ha, hb, hab]
  · by_cases hb : (b : ℕ) < 2 ^ n
    · have hab : a ≠ b := fun h => ha (h ▸ hb)
      simp [ha, hb, hab]
    · have e : ((a : ℕ) - 2 ^ n = b - 2 ^ n) ↔ a = b := by
        rw [Fin.ext_iff]; omega
      simp [ha, hb, e]

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (2 ^ (n + 1)) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.KantorDoublesGrassmannPoisson.basis n ℂ) (Catalogue.KantorDoublesGrassmannPoisson.basis n ℂ) (Catalogue.KantorDoublesGrassmannPoisson.basis n ℂ) (Catalogue.kantorDoubleGrassmannMultiplication n ℂ)) := by
  have _hn := h_n
  rw [Catalogue.kantorDoubleGrassmannMultiplication, KantorDoublesGrassmannPoisson.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact priv_le _ (d := 2 ^ (n + 1)) id (fun _ => ⟨0, Nat.two_pow_pos _⟩) id
    (fun a b hab => by simp only [id_eq]; rw [kantor_zero_row, ite_eq_right hab])
    (fun a => by simp only [id_eq]; rw [kantor_zero_row, ite_eq_left rfl]; exact one_ne_zero)

end KantorDoublesGrassmannPoisson.R004433