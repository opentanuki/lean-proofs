import Catalogue.SymplecticBlockLieAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Catalogue.Properties.SymplecticBlockLieAlgebras
import Mathlib.Algebra.Field.ZMod

namespace SymplecticBlockLieAlgebras.R004589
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


/-- The form `ω` is nondegenerate: every nonzero `γ` pairs nontrivially with some `α`. -/
theorem omega_nondeg (m p : ℕ) (γ : Fin (2 * m) → ZMod p) (hγ : γ ≠ 0) :
    ∃ α, SymplecticBlockLieAlgebras.omega m p α γ ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hγ
  by_cases hlt : (i : ℕ) < m
  · refine ⟨Pi.single (⟨m + i, by omega⟩ : Fin (2 * m)) (-1 : ZMod p), ?_⟩
    unfold SymplecticBlockLieAlgebras.omega
    rw [Finset.sum_eq_single (⟨i, hlt⟩ : Fin m)]
    · have h1 : (⟨(i : ℕ), by omega⟩ : Fin (2 * m)) ≠ ⟨m + i, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [Pi.single_apply, h1, ite_false, ite_true, zero_mul, zero_sub, neg_mul, one_mul,
        neg_neg]
      simpa using hi
    · intro b _ hb
      have h1 : (⟨(b : ℕ), by omega⟩ : Fin (2 * m)) ≠ ⟨m + i, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h2 : (⟨m + (b : ℕ), by omega⟩ : Fin (2 * m)) ≠ ⟨m + i, by omega⟩ := by
        intro h; apply hb; have := congrArg Fin.val h; simp at this; exact Fin.ext (by simp; omega)
      simp [h1, h2]
    · simp
  · have hj : (i : ℕ) - m < m := by omega
    refine ⟨Pi.single (⟨(i : ℕ) - m, by omega⟩ : Fin (2 * m)) (1 : ZMod p), ?_⟩
    unfold SymplecticBlockLieAlgebras.omega
    rw [Finset.sum_eq_single (⟨(i : ℕ) - m, hj⟩ : Fin m)]
    · have h3 : (⟨m + ((i : ℕ) - m), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp; omega)
      have h1 : i ≠ (⟨(i : ℕ) - m, by omega⟩ : Fin (2 * m)) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simpa [Pi.single_apply, h3, h1] using hi
    · intro b _ hb
      have h1 : (⟨(b : ℕ), by omega⟩ : Fin (2 * m)) ≠ ⟨(i : ℕ) - m, by omega⟩ := by
        intro h; apply hb; have := congrArg Fin.val h; simp at this; exact Fin.ext (by simp; omega)
      have h2 : (⟨m + (b : ℕ), by omega⟩ : Fin (2 * m)) ≠ ⟨(i : ℕ) - m, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [h1, h2]
    · simp

theorem vec_ne_zero (m p : ℕ) [Fact p.Prime] (c : Fin (p ^ (2 * m) - 1)) :
    SymplecticBlockLieAlgebras.vec m p c ≠ 0 := by
  intro h
  have hp : 0 < p ^ (2 * m) := pow_pos (Fact.out : p.Prime).pos _
  have := cast_digitsVec_injective (b := p) (2 * m) (t := c + 1) (t' := 0) (by omega) hp
    (fun i => by
      have := congrFun h i
      simp only [SymplecticBlockLieAlgebras.vec, Pi.zero_apply] at this
      rw [this]
      simp [digitsVec])
  omega

theorem main (m p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_p : 5 ≤ p) :
    (p ^ (2 * m) - 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.SymplecticBlockLieAlgebras.basis m p F) (Catalogue.SymplecticBlockLieAlgebras.basis m p F) (Catalogue.SymplecticBlockLieAlgebras.basis m p F) (Catalogue.symplecticBlockLieBracket m p F)) := by
  classical
  have _hp := h_p
  rw [Catalogue.symplecticBlockLieBracket, SymplecticBlockLieAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  have key : ∀ c : Fin (p ^ (2 * m) - 1), ∃ a b : Fin (p ^ (2 * m) - 1),
      SymplecticBlockLieAlgebras.vec m p a + SymplecticBlockLieAlgebras.vec m p b =
        SymplecticBlockLieAlgebras.vec m p c ∧
      SymplecticBlockLieAlgebras.omega m p (SymplecticBlockLieAlgebras.vec m p a)
        (SymplecticBlockLieAlgebras.vec m p b) ≠ 0 := by
    intro c
    set γ := SymplecticBlockLieAlgebras.vec m p c
    obtain ⟨α, hα⟩ := omega_nondeg m p γ (vec_ne_zero m p c)
    have hα0 : α ≠ 0 := by
      rintro rfl
      apply hα
      simp [SymplecticBlockLieAlgebras.omega]
    have hαα : SymplecticBlockLieAlgebras.omega m p α α = 0 := by
      simp only [SymplecticBlockLieAlgebras.omega]
      exact Finset.sum_eq_zero fun i _ => by ring
    have hαn : SymplecticBlockLieAlgebras.omega m p α (-α) = 0 := by
      simp only [SymplecticBlockLieAlgebras.omega, Pi.neg_apply]
      exact Finset.sum_eq_zero fun i _ => by ring
    have hβ0 : γ + -α ≠ 0 := by
      intro h
      apply hα
      rw [show γ = α by rw [← sub_eq_zero, sub_eq_add_neg]; exact h, hαα]
    obtain ⟨a, ha⟩ := SymplecticBlockLieAlgebras.exists_index α hα0
    obtain ⟨b, hb⟩ := SymplecticBlockLieAlgebras.exists_index (γ + -α) hβ0
    refine ⟨a, b, by rw [ha, hb]; abel, ?_⟩
    rw [ha, hb, SymplecticBlockLieAlgebras.omega_add_right, hαn, add_zero]
    exact hα
  choose fa fb hfab hfom using key
  refine priv_le (SymplecticBlockLieAlgebras.tensor m p F) id fa fb (fun c c' hcc => ?_)
    (fun c => ?_)
  · simp only [SymplecticBlockLieAlgebras.tensor, id]
    rw [ite_eq_right]
    intro h
    exact hcc (SymplecticBlockLieAlgebras.vec_injective (h.trans (hfab c)).symm)
  · simp only [SymplecticBlockLieAlgebras.tensor, id]
    rw [ite_eq_left (hfab c).symm]
    exact (map_ne_zero_iff _ (ZMod.castHom (dvd_refl p) F).injective).mpr (hfom c)

end SymplecticBlockLieAlgebras.R004589