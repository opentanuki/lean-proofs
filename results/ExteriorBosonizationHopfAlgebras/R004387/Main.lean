import Mathlib.Basic.Complex.Basic
import Catalogue.ExteriorBosonizationHopfAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace ExteriorBosonizationHopfAlgebras.R004387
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


theorem and_xor_mask (n I : ℕ) (hI : I < 2 ^ n) : I &&& (I ^^^ (2 ^ n - 1)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases hk : k < n
  · cases I.testBit k <;> simp [hk]
  · have : I.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hI
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this]

theorem xor_xor_mask (I : ℕ) (M : ℕ) : I ^^^ (I ^^^ M) = M := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem ebos_ne (n : ℕ) (u v w : Fin 2 × Fin (2 ^ n)) (h1 : (u.2 : ℕ) &&& v.2 = 0)
    (h2 : (u.2 : ℕ) ^^^ v.2 = w.2) (h3 : ((u.1 : ℕ) + v.1) % 2 = w.1) :
    ExteriorBosonizationHopfAlgebras.tensor n ℂ ((ExteriorBosonizationHopfAlgebras.indexEquiv n).symm u)
      ((ExteriorBosonizationHopfAlgebras.indexEquiv n).symm v)
      ((ExteriorBosonizationHopfAlgebras.indexEquiv n).symm w) ≠ 0 := by
  simp only [ExteriorBosonizationHopfAlgebras.tensor, HopfQuiverLocal.numbered,
    Equiv.apply_symm_apply, HopfQuiverLocal.relTensor, ExteriorBosonizationHopfAlgebras.sign]
  rw [ite_eq_left ⟨h1, h2, h3⟩]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (2 ^ (n + 2) - 2) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.ExteriorBosonizationHopfAlgebras.basis n ℂ) (Catalogue.ExteriorBosonizationHopfAlgebras.basis n ℂ) (Catalogue.ExteriorBosonizationHopfAlgebras.basis n ℂ) (Catalogue.exteriorBosonizationMultiplication n ℂ)) := by
  have _hn := h_n
  rw [Catalogue.exteriorBosonizationMultiplication, ExteriorBosonizationHopfAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  set e := ExteriorBosonizationHopfAlgebras.indexEquiv n
  have hM : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) one_pos
  let top : Fin 2 × Fin (2 ^ n) := (0, ⟨2 ^ n - 1, hM⟩)
  have h := cover_le (ExteriorBosonizationHopfAlgebras.tensor n ℂ) {e.symm top}
    (fun x => ?_) (fun y => ?_)
  · simp only [Finset.card_singleton] at h
    have e2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    omega
  · obtain ⟨u, rfl⟩ := e.symm.surjective x
    refine ⟨e.symm (u.1, ⟨(u.2 : ℕ) ^^^ (2 ^ n - 1), Nat.xor_lt_two_pow u.2.isLt hM⟩),
      e.symm top, Finset.mem_singleton_self _, ebos_ne n _ _ _ ?_ ?_ ?_⟩
    · exact and_xor_mask n u.2 u.2.isLt
    · exact xor_xor_mask _ _
    · simp only [top, Fin.val_zero]
      omega
  · obtain ⟨v, rfl⟩ := e.symm.surjective y
    refine ⟨e.symm (v.1, ⟨(v.2 : ℕ) ^^^ (2 ^ n - 1), Nat.xor_lt_two_pow v.2.isLt hM⟩),
      e.symm top, Finset.mem_singleton_self _, ebos_ne n _ _ _ ?_ ?_ ?_⟩
    · rw [Nat.and_comm]
      exact and_xor_mask n v.2 v.2.isLt
    · simp only
      rw [Nat.xor_comm]
      exact xor_xor_mask _ _
    · simp only [top, Fin.val_zero]
      omega

end ExteriorBosonizationHopfAlgebras.R004387