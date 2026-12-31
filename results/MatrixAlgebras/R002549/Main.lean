import Mathlib.Basic.Complex.Basic
import Catalogue.Maps.MatrixProductsWithARowSwappedFactor
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace MatrixAlgebras.R002549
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

/-- Private monomials in the standard bases give a lower bound for a map between coordinate
spaces. -/
theorem priv_le_coord {F : Type} [Field F] {a b c : ℕ}
    (f : (Fin a → F) →ₗ[F] (Fin b → F) →ₗ[F] (Fin c → F)) {d : ℕ} (s : Fin d → Fin c)
    (i : Fin d → Fin a) (j : Fin d → Fin b)
    (hz : ∀ x y, x ≠ y → f (Pi.single (i x) 1) (Pi.single (j x) 1) (s y) = 0)
    (hnz : ∀ x, f (Pi.single (i x) 1) (Pi.single (j x) 1) (s x) ≠ 0) :
    d ≤ StraightLine.totalComplexity (coordinatePolynomials f) := by
  rw [coordinatePolynomials_eq_bilinearPolynomial]
  refine priv_le _ s i j (fun x y h => ?_) (fun x => ?_)
  · simpa only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr] using hz x y h
  · simpa only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr] using hnz x


theorem rs_entry (m : ℕ) (r r' j' j'' kk : Fin 2) (c c' : Fin m) :
    Catalogue.matrixProductsWithARowSwappedFactor ℂ m (Pi.single (finProdFinEquiv (r', j')) 1)
      (Pi.single (finProdFinEquiv (j'', c')) 1) (finProdFinEquiv (kk, finProdFinEquiv (r, c))) =
      if r' = r ∧ c' = c ∧ (j'' : ℕ) = (if kk = 0 then (j' : ℕ) else 1 - j') then 1 else 0 := by
  fin_cases kk <;> simp [-finProdFinEquiv_symm_apply, Catalogue.matrixProductsWithARowSwappedFactor,
    vecOfMatrix, Matrix.mul_apply, denseOfCoords, Pi.single_apply, Fin.sum_univ_two]
  all_goals (fin_cases j' <;> fin_cases j'' <;> by_cases hr : r = r' <;> by_cases hc : c = c' <;>
    simp_all [eq_comm])

theorem main (m : ℕ) :
    (4 * m) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.matrixProductsWithARowSwappedFactor ℂ m)) := by
  rw [show 4 * m = 2 * (2 * m) by ring]
  refine priv_le_coord (Catalogue.matrixProductsWithARowSwappedFactor ℂ m) (d := 2 * (2 * m)) id
    (fun x => finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1, (0 : Fin 2)))
    (fun x => finProdFinEquiv ((finProdFinEquiv.symm x).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2)) (fun x y hxy => ?_) (fun x => ?_)
  · obtain ⟨⟨kx, ex⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨rx, cx⟩, rfl⟩ := finProdFinEquiv.surjective ex
    obtain ⟨⟨ky, ey⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨ry, cy⟩, rfl⟩ := finProdFinEquiv.surjective ey
    simp only [id, Equiv.symm_apply_apply]
    rw [rs_entry, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    apply hxy
    subst h1 h2
    fin_cases kx <;> fin_cases ky <;> simp_all
  · obtain ⟨⟨kx, ex⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨rx, cx⟩, rfl⟩ := finProdFinEquiv.surjective ex
    simp only [id, Equiv.symm_apply_apply]
    rw [rs_entry, ite_eq_left (by fin_cases kx <;> simp)]
    exact one_ne_zero

end MatrixAlgebras.R002549