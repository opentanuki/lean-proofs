import Catalogue.JordanSuperalgebrasVectorType
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace JordanSuperalgebrasVectorType.R004469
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


theorem vt_row (p : ℕ) (F : Type) [Field F] (hp : 0 < p) (a c : Fin (2 * p)) :
    JordanSuperalgebrasVectorType.tensor p F (finProdFinEquiv ((0 : Fin 2), ⟨0, hp⟩)) a c =
      if a = c then 1 else 0 := by
  obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨s'', l⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [JordanSuperalgebrasVectorType.tensor, JordanSuperalgebrasVectorType.coeff,
    truncMulCoeff, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  fin_cases s <;> fin_cases s'' <;> simp [Fin.ext_iff, eq_comm]

theorem main (p : ℕ) (F : Type) [Field F] :
    (2 * p) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.JordanSuperalgebrasVectorType.basis p F) (Catalogue.JordanSuperalgebrasVectorType.basis p F) (Catalogue.JordanSuperalgebrasVectorType.basis p F) (Catalogue.vectorTypeJordanSuperalgebraMultiplication p F)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Nat.zero_le _
  rw [Catalogue.vectorTypeJordanSuperalgebraMultiplication, JordanSuperalgebrasVectorType.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact priv_le _ (d := 2 * p) id (fun _ => finProdFinEquiv ((0 : Fin 2), ⟨0, hp⟩)) id
    (fun a b hab => by simp only [id_eq]; rw [vt_row p F hp, ite_eq_right hab])
    (fun a => by simp only [id_eq]; rw [vt_row p F hp, ite_eq_left rfl]; exact one_ne_zero)

end JordanSuperalgebrasVectorType.R004469