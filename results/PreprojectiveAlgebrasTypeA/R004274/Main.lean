import Mathlib.Basic.Complex.Basic
import Catalogue.PreprojectiveAlgebrasTypeA
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace PreprojectiveAlgebrasTypeA.R004274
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

/-- Counting variables with a covering set `S` of outputs: if every variable has a nonzero
coefficient in some output of `S`, every program performs at least `m + n - |S|` operations. -/
theorem cover_le {R : Type} [CommRing R] {m n k : ℕ} (T : Tensor m n k R) (S : Finset (Fin k))
    (h₁ : ∀ i, ∃ j, ∃ o ∈ S, T i j o ≠ 0) (h₂ : ∀ j, ∃ i, ∃ o ∈ S, T i j o ≠ 0) :
    m + n ≤ S.card + StraightLine.totalComplexity T.bilinearPolynomial := by
  classical
  have hall : ∀ x : Fin (m + n), x ∈ S.biUnion fun o => (T.bilinearPolynomial o).vars := by
    intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · obtain ⟨j, o, ho, h⟩ := h₁ i
      exact Finset.mem_biUnion.mpr ⟨o, ho, T.castAdd_mem_vars_bilinearPolynomial h⟩
    · obtain ⟨i, o, ho, h⟩ := h₂ j
      exact Finset.mem_biUnion.mpr ⟨o, ho, T.natAdd_mem_vars_bilinearPolynomial h⟩
  have h := StraightLine.card_vars_le_card_add_totalComplexity T.bilinearPolynomial
    (T.exists_computableWithin_bilinearPolynomial _) S (fun x _ => hall x)
  have huniv : (Finset.univ.biUnion fun o => (T.bilinearPolynomial o).vars) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨o, -, hx⟩ := Finset.mem_biUnion.mp (hall x)
    exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, hx⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- `cover_le` for a tensor that is the image of an integer tensor, over a field of
characteristic zero. -/
theorem cover_le_int {F : Type} [Field F] [CharZero F] {m n k : ℕ} (T : Tensor m n k F)
    (Tz : Tensor m n k ℤ) (hT : ∀ i j o, T i j o = (Tz i j o : F)) (S : Finset (Fin k))
    (h₁ : ∀ i, ∃ j, ∃ o ∈ S, Tz i j o ≠ 0) (h₂ : ∀ j, ∃ i, ∃ o ∈ S, Tz i j o ≠ 0) :
    m + n ≤ S.card + StraightLine.totalComplexity T.bilinearPolynomial :=
  cover_le T S (fun i => by
      obtain ⟨j, o, ho, h⟩ := h₁ i
      exact ⟨j, o, ho, by rw [hT]; exact_mod_cast h⟩)
    (fun j => by
      obtain ⟨i, o, ho, h⟩ := h₂ j
      exact ⟨i, o, ho, by rw [hT]; exact_mod_cast h⟩)


/-- The integer structure constants of `Π(A_n)`. -/
def ppZ (n : ℕ) : Tensor (n * (n + 1) * (n + 2) / 6) (n * (n + 1) * (n + 2) / 6)
    (n * (n + 1) * (n + 2) / 6) ℤ :=
  HopfQuiverLocal.numbered (PreprojectiveAlgebrasTypeA.indexEquiv n)
    (HopfQuiverLocal.relTensor PreprojectiveAlgebrasTypeA.IsProduct fun _ _ => 1)

theorem pp_cast (n : ℕ) (i j k) :
    PreprojectiveAlgebrasTypeA.tensor n ℂ i j k = (ppZ n i j k : ℂ) := by
  simp only [PreprojectiveAlgebrasTypeA.tensor, HopfQuiverLocal.numbered,
    HopfQuiverLocal.relTensor, ppZ]
  split_ifs <;> simp

theorem main  :
    17 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.PreprojectiveAlgebrasTypeA.basis 3 ℂ) (Catalogue.PreprojectiveAlgebrasTypeA.basis 3 ℂ) (Catalogue.PreprojectiveAlgebrasTypeA.basis 3 ℂ) (Catalogue.preprojectiveTypeAMultiplication 3 ℂ)) := by
  rw [Catalogue.preprojectiveTypeAMultiplication, PreprojectiveAlgebrasTypeA.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  have h := cover_le_int (PreprojectiveAlgebrasTypeA.tensor 3 ℂ) (ppZ 3) (pp_cast 3) {2, 6, 9}
    (by decide +kernel) (by decide +kernel)
  have hc : ({2, 6, 9} : Finset (Fin (3 * (3 + 1) * (3 + 2) / 6))).card = 3 := by decide
  omega

end PreprojectiveAlgebrasTypeA.R004274