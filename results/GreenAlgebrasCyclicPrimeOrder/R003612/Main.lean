import Mathlib.Basic.Complex.Basic
import Catalogue.GreenAlgebrasCyclicPrimeOrder
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace GreenAlgebrasCyclicPrimeOrder.R003612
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


theorem main (p : ℕ) [Fact p.Prime] :
    (p) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.GreenAlgebrasCyclicPrimeOrder.basis p ℂ) (Catalogue.GreenAlgebrasCyclicPrimeOrder.basis p ℂ) (Catalogue.GreenAlgebrasCyclicPrimeOrder.basis p ℂ) (Catalogue.greenAlgebraMultiplication p ℂ)) := by
  rw [Catalogue.greenAlgebraMultiplication, coordinatePolynomialsIn_mul]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : GreenAlgebrasCyclicPrimeOrder.basis p ℂ ⟨0, hp⟩ = 1 := by
    rw [GreenAlgebrasCyclicPrimeOrder.basis_apply]
    simp
  have hT : ∀ b c : Fin p, structureTensor (GreenAlgebrasCyclicPrimeOrder.basis p ℂ) ⟨0, hp⟩ b c =
      if b = c then 1 else 0 := by
    intro b c
    rw [structureTensor_apply, h1, one_mul, Module.Basis.repr_self, Finsupp.single_apply]
  exact priv_le _ (d := p) id (fun _ => ⟨0, hp⟩) id
    (fun a b hab => by simp only [id_eq]; rw [hT, ite_eq_right hab])
    (fun a => by simp only [id_eq]; rw [hT, ite_eq_left rfl]; exact one_ne_zero)

end GreenAlgebrasCyclicPrimeOrder.R003612