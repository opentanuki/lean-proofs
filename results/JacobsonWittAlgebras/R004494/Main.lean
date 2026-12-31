import Catalogue.JacobsonWittAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Catalogue.Properties.Families.ModularLieAlgebras

namespace JacobsonWittAlgebras.R004494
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


theorem jw_der_lt {n p : ℕ} (hp : 0 < p) (a : Fin (n * p ^ n)) :
    JacobsonWittAlgebras.der n p a < n := by
  unfold JacobsonWittAlgebras.der
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp n)]
  exact a.isLt

theorem jw_eq {n p : ℕ} (hp : 0 < p) (a b : Fin (n * p ^ n))
    (h1 : JacobsonWittAlgebras.der n p a = JacobsonWittAlgebras.der n p b)
    (h2 : JacobsonWittAlgebras.expo n p a = JacobsonWittAlgebras.expo n p b) : a = b := by
  have hP := pow_pos hp n
  have hm : (a : ℕ) % p ^ n = (b : ℕ) % p ^ n :=
    digitsVec_injective n (Nat.mod_lt _ hP) (Nat.mod_lt _ hP) h2
  unfold JacobsonWittAlgebras.der at h1
  exact Fin.ext (by rw [← Nat.div_add_mod (a : ℕ) (p ^ n), ← Nat.div_add_mod (b : ℕ) (p ^ n), h1, hm])

/-- The index of `x^α ∂_i`. -/
noncomputable def jwEnc (n p : ℕ) (_hp : 0 < p) (i : ℕ) (hi : i < n) (α : Fin n → ℕ)
    (hα : ∀ s, α s < p) : Fin (n * p ^ n) :=
  ⟨i * p ^ n + Classical.choose (exists_digitsVec_eq n α hα), by
    have h := (Classical.choose_spec (exists_digitsVec_eq n α hα)).1
    have : (i + 1) * p ^ n ≤ n * p ^ n := Nat.mul_le_mul_right _ hi
    nlinarith⟩

theorem jwEnc_der (n p : ℕ) (hp : 0 < p) (i : ℕ) (hi : i < n) (α : Fin n → ℕ) (hα : ∀ s, α s < p) :
    JacobsonWittAlgebras.der n p (jwEnc n p hp i hi α hα) = i := by
  have h := (Classical.choose_spec (exists_digitsVec_eq n α hα)).1
  unfold JacobsonWittAlgebras.der jwEnc
  simp only
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos hp n), Nat.div_eq_of_lt h, zero_add]

theorem jwEnc_expo (n p : ℕ) (hp : 0 < p) (i : ℕ) (hi : i < n) (α : Fin n → ℕ) (hα : ∀ s, α s < p) :
    JacobsonWittAlgebras.expo n p (jwEnc n p hp i hi α hα) = α := by
  have h := Classical.choose_spec (exists_digitsVec_eq n α hα)
  unfold JacobsonWittAlgebras.expo jwEnc
  simp only
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.1, h.2]

theorem jw_expo_lt {n p : ℕ} (hp : 0 < p) (a : ℕ) (s : Fin n) :
    JacobsonWittAlgebras.expo n p a s < p := digitsVec_lt hp n _ s

/-- A `part` whose fifth argument vanishes is zero. -/
theorem jw_part_zero (n : ℕ) (F : Type) [Field F] (i j l : ℕ) (α γ : Fin n → ℕ) :
    JacobsonWittAlgebras.part n F i j l α (fun _ => 0) γ = 0 := by
  unfold JacobsonWittAlgebras.part
  rw [ite_eq_right]
  rintro ⟨-, t, -, ht, -⟩
  simp at ht

/-- The coefficient of `x^{γ'} ∂_{l'}` in `x^α ∂_i(x^β) ∂_j` when `α + β = γ + ε_i`. -/
theorem jw_part (n : ℕ) (F : Type) [Field F] (i : Fin n) (j l' : ℕ) (α β γ γ' : Fin n → ℕ)
    (hab : ∀ s, α s + β s = γ s + if s = i then 1 else 0) (h1 : 1 ≤ β i) :
    JacobsonWittAlgebras.part n F i j l' α β γ' =
      if l' = j ∧ γ' = γ then ((β i : ℕ) : F) else 0 := by
  unfold JacobsonWittAlgebras.part
  have hsum : (∑ t : Fin n, if (t : ℕ) = (i : ℕ) then β t else 0) = β i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      have : ¬ ((b : ℕ) = i) := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  by_cases h : l' = j ∧ γ' = γ
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, i, rfl, h1, fun s => by simp only [Fin.val_inj]; exact (hab s).symm⟩,
      hsum, ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right, ite_eq_right h]
    rintro ⟨hl, t, ht, -, hall⟩
    apply h
    refine ⟨hl, funext fun s => ?_⟩
    have h3 := hall s
    have h4 := hab s
    by_cases hs : s = i
    · subst hs; simp at h3 h4; omega
    · have h2 : ¬ ((s : ℕ) = i) := fun h => hs (Fin.ext h)
      simp [h2, hs] at h3 h4; omega

/-- A `part` whose derivation index differs from the only index with a positive exponent is
zero. -/
theorem jw_part_ne (n : ℕ) (F : Type) [Field F] (l : ℕ) (i1 : Fin n) (hl : (i1 : ℕ) ≠ l)
    (j l' : ℕ) (α γ' : Fin n → ℕ) :
    JacobsonWittAlgebras.part n F l j l' α (fun s => if s = i1 then 1 else 0) γ' = 0 := by
  unfold JacobsonWittAlgebras.part
  rw [ite_eq_right]
  rintro ⟨-, t, ht, h1, -⟩
  by_cases h : t = i1
  · subst h; exact hl ht
  · simp [h] at h1

theorem jw_ite_lt {n p : ℕ} (hp : 2 ≤ p) (i s : Fin n) : (if s = i then 1 else 0) < p := by
  split <;> omega

theorem jw_main (n p : ℕ) [hpr : Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_n : 2 ≤ n) :
    n * p ^ n ≤ StraightLine.totalComplexity (JacobsonWittAlgebras.tensor n p F).bilinearPolynomial := by
  classical
  have hp : 0 < p := hpr.out.pos
  have hp2 := hpr.out.two_le
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → ((k : ℕ) : F) ≠ 0 := by
    intro k h1 h2 h
    rw [CharP.cast_eq_zero_iff F p] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hl : ∀ c : Fin (n * p ^ n), JacobsonWittAlgebras.der n p c < n := fun c => jw_der_lt hp c
  have hγ : ∀ (c : Fin (n * p ^ n)) s, JacobsonWittAlgebras.expo n p c s < p :=
    fun c s => jw_expo_lt hp _ s
  -- the index `i1 ≠ l` used when every exponent is `p - 1`
  have hi1 : ∀ c : Fin (n * p ^ n),
      (if JacobsonWittAlgebras.der n p c = 0 then 1 else 0) < n := fun c => by split_ifs <;> omega
  let I : Fin (n * p ^ n) → Fin (n * p ^ n) := fun c =>
    if h : ∃ s, JacobsonWittAlgebras.expo n p c s + 1 < p then
      jwEnc n p hp ((Classical.choose h : Fin n) : ℕ) (Classical.choose h).isLt (fun _ => 0)
        (fun _ => hp)
    else jwEnc n p hp (if JacobsonWittAlgebras.der n p c = 0 then 1 else 0) (hi1 c)
      (fun s => if s = ⟨_, hi1 c⟩ then 1 else 0) (fun s => jw_ite_lt hp2 _ s)
  let J : Fin (n * p ^ n) → Fin (n * p ^ n) := fun c =>
    if h : ∃ s, JacobsonWittAlgebras.expo n p c s + 1 < p then
      jwEnc n p hp (JacobsonWittAlgebras.der n p c) (hl c)
        (fun s => JacobsonWittAlgebras.expo n p c s + if s = Classical.choose h then 1 else 0)
        (fun s => by
          have h0 := Classical.choose_spec h
          split_ifs with hs
          · rw [hs]; exact h0
          · have := hγ c s; omega)
    else c
  have key : ∀ c c', JacobsonWittAlgebras.tensor n p F (I c) (J c) c' =
      if JacobsonWittAlgebras.der n p c' = JacobsonWittAlgebras.der n p c ∧
          JacobsonWittAlgebras.expo n p c' = JacobsonWittAlgebras.expo n p c then
        (if h : ∃ s, JacobsonWittAlgebras.expo n p c s + 1 < p then
          ((JacobsonWittAlgebras.expo n p c (Classical.choose h) + 1 : ℕ) : F)
          else ((JacobsonWittAlgebras.expo n p c ⟨_, hi1 c⟩ : ℕ) : F))
      else 0 := by
    intro c c'
    by_cases h : ∃ s, JacobsonWittAlgebras.expo n p c s + 1 < p
    · simp only [I, J]
      rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
      unfold JacobsonWittAlgebras.tensor
      rw [jwEnc_der, jwEnc_der, jwEnc_expo, jwEnc_expo, jw_part_zero, sub_zero]
      rw [jw_part n F (Classical.choose h) _ _ (fun _ => 0) _ (JacobsonWittAlgebras.expo n p c) _
        (fun s => by simp) (by simp)]
      simp
    · simp only [I, J]
      rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
      unfold JacobsonWittAlgebras.tensor
      rw [jwEnc_der, jwEnc_expo]
      have hne : ((⟨_, hi1 c⟩ : Fin n) : ℕ) ≠ JacobsonWittAlgebras.der n p c := by
        simp only
        split_ifs <;> omega
      rw [jw_part_ne n F _ ⟨_, hi1 c⟩ hne, sub_zero]
      have hall : ∀ s, JacobsonWittAlgebras.expo n p c s = p - 1 := by
        intro s
        have := hγ c s
        by_contra hs
        exact h ⟨s, by omega⟩
      rw [jw_part n F ⟨_, hi1 c⟩ _ _ _ _ (JacobsonWittAlgebras.expo n p c) _
        (fun s => by rw [Nat.add_comm]) (by rw [hall]; omega)]
  refine priv_le (JacobsonWittAlgebras.tensor n p F) id I J (fun a b hab => ?_) (fun a => ?_)
  · simp only [id]
    rw [key, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hab (jw_eq hp _ _ h1 h2).symm
  · simp only [id]
    rw [key, ite_eq_left ⟨rfl, rfl⟩]
    by_cases h : ∃ s, JacobsonWittAlgebras.expo n p a s + 1 < p
    · rw [dite_eq_left h]
      have := Classical.choose_spec h
      exact hcast _ (by omega) this
    · rw [dite_eq_right h]
      have hall : JacobsonWittAlgebras.expo n p a ⟨_, hi1 a⟩ + 1 = p := by
        have := hγ a ⟨_, hi1 a⟩
        by_contra hs
        exact h ⟨⟨_, hi1 a⟩, by omega⟩
      exact hcast _ (by omega) (by omega)

theorem main (n p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_n : 2 ≤ n) (h_p : 5 ≤ p) :
    (n * p ^ n) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.JacobsonWittAlgebras.basis n p F) (Catalogue.JacobsonWittAlgebras.basis n p F) (Catalogue.JacobsonWittAlgebras.basis n p F) (Catalogue.jacobsonWittBracket n p F)) := by
  have _hp := h_p
  rw [Catalogue.jacobsonWittBracket, JacobsonWittAlgebras.basis, coordinatePolynomialsIn_mul,
    StructAlg.structureTensor_basis]
  exact jw_main n p F h_n

end JacobsonWittAlgebras.R004494