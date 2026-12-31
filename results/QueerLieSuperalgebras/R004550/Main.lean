import Mathlib.Basic.Complex.Basic
import Catalogue.QueerLieSuperalgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace QueerLieSuperalgebras.R004550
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


theorem unitMat_mul (n : ℕ) (R : Type) [CommRing R] (i j k l : Fin n) :
    QueerLieSuperalgebras.unitMat n R i j * QueerLieSuperalgebras.unitMat n R k l =
      if j = k then QueerLieSuperalgebras.unitMat n R i l else 0 := by
  ext r s
  simp only [QueerLieSuperalgebras.unitMat, Matrix.mul_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases h1 : (r : ℕ) = i <;> by_cases h2 : (s : ℕ) = l <;>
        simp [h1, h2, QueerLieSuperalgebras.unitMat]
    · intro b _ hb
      have : ¬ ((b : ℕ) = j) := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : (b : ℕ) = j
    · have : ¬ ((b : ℕ) = k) := fun h => hjk (Fin.ext (h1.symm.trans h))
      simp [this]
    · simp [h1]

theorem coord_eq (n : ℕ) (c : ℕ) (hc : (QueerLieSuperalgebras.pos n c).1 < n)
    (hc2 : (QueerLieSuperalgebras.pos n c).2 < n) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    QueerLieSuperalgebras.coord n c M =
      if n ^ 2 ≤ c then M (Sum.inl ⟨_, hc⟩) (Sum.inr ⟨_, hc2⟩)
      else M (Sum.inl ⟨_, hc⟩) (Sum.inl ⟨_, hc2⟩) := by
  unfold QueerLieSuperalgebras.coord
  rw [Finset.sum_eq_single ⟨_, hc⟩, Finset.sum_eq_single ⟨_, hc2⟩]
  · simp
  · intro b _ hb
    have : ¬ ((b : ℕ) = (QueerLieSuperalgebras.pos n c).2) := fun h => hb (Fin.ext h)
    simp [this]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun s _ => ?_
    have : ¬ ((b : ℕ) = (QueerLieSuperalgebras.pos n c).1) := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-- The index of the basis element of parity `t` at position `(i, j)`. -/
def qenc (n : ℕ) (t : Fin 2) (i j : Fin n) : Fin (2 * n ^ 2) :=
  ⟨t * n ^ 2 + i * n + j, by
    have hi := i.isLt
    have hj := j.isLt
    have ht := t.isLt
    have h1 : (i : ℕ) * n + j < n ^ 2 := by nlinarith
    have h2 : (t : ℕ) * n ^ 2 ≤ n ^ 2 := by
      have : (t : ℕ) ≤ 1 := by omega
      nlinarith
    nlinarith⟩

theorem qenc_val (n : ℕ) (t : Fin 2) (i j : Fin n) :
    (qenc n t i j : ℕ) = t * n ^ 2 + i * n + j := rfl

theorem pos_qenc (n : ℕ) (t : Fin 2) (i j : Fin n) :
    QueerLieSuperalgebras.pos n (qenc n t i j) = ((i : ℕ), (j : ℕ)) := by
  have hi := i.isLt
  have hj := j.isLt
  have hpos : 0 < n := by omega
  have h1 : (i : ℕ) * n + j < n ^ 2 := by nlinarith
  have key : ((i : ℕ) * n + j) / n = i ∧ ((i : ℕ) * n + j) % n = j := by
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  unfold QueerLieSuperalgebras.pos
  rw [qenc_val]
  fin_cases t
  · simp only [zero_mul, zero_add]
    rw [ite_eq_right (by omega), key.1, key.2]
  · simp only [one_mul]
    rw [ite_eq_left (by omega), show n ^ 2 + i * n + j - n ^ 2 = i * n + j by omega, key.1]
    rw [show n ^ 2 + (i : ℕ) * n + j = (i * n + j) + n * n by ring, Nat.add_mul_mod_self_right,
      key.2]

theorem le_qenc_iff (n : ℕ) (t : Fin 2) (i j : Fin n) :
    n ^ 2 ≤ (qenc n t i j : ℕ) ↔ (t : ℕ) = 1 := by
  rw [qenc_val]
  have hi := i.isLt
  have hj := j.isLt
  have h1 : (i : ℕ) * n + j < n ^ 2 := by nlinarith
  have ht := t.isLt
  rcases (by omega : (t : ℕ) = 0 ∨ (t : ℕ) = 1) with h | h
  · rw [h, zero_mul, zero_add]
    omega
  · rw [h, one_mul]
    omega

theorem coord_qenc (n : ℕ) (t : Fin 2) (p q : Fin n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    QueerLieSuperalgebras.coord n (qenc n t p q) M =
      if (t : ℕ) = 1 then M (Sum.inl p) (Sum.inr q) else M (Sum.inl p) (Sum.inl q) := by
  unfold QueerLieSuperalgebras.coord
  rw [pos_qenc, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp only [and_self, ite_true, le_qenc_iff]
  · intro b _ hb
    have : ¬ ((b : ℕ) = q) := fun h => hb (Fin.ext h)
    simp [this]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    have : ¬ ((b : ℕ) = p) := fun h => hb (Fin.ext h)
    simp [this]
  · simp

theorem basisMat_qenc (n : ℕ) (t : Fin 2) (i j : Fin n) :
    QueerLieSuperalgebras.basisMat n ℂ (qenc n t i j) =
      if (t : ℕ) = 1 then
        Matrix.fromBlocks 0 (QueerLieSuperalgebras.unitMat n ℂ i j)
          (QueerLieSuperalgebras.unitMat n ℂ i j) 0
      else
        Matrix.fromBlocks (QueerLieSuperalgebras.unitMat n ℂ i j) 0 0
          (QueerLieSuperalgebras.unitMat n ℂ i j) := by
  unfold QueerLieSuperalgebras.basisMat
  rw [pos_qenc]
  simp only [le_qenc_iff]

theorem parity_qenc (n : ℕ) (t : Fin 2) (i j : Fin n) :
    QueerLieSuperalgebras.parity n (qenc n t i j) = t := by
  unfold QueerLieSuperalgebras.parity
  simp only [le_qenc_iff]
  fin_cases t <;> simp

/-- The structure constants of `𝔮(n)` in the basis `qenc`. -/
theorem qT (n : ℕ) (t t' t'' : Fin 2) (i j k l p q : Fin n) :
    QueerLieSuperalgebras.tensor n ℂ (qenc n t i j) (qenc n t' k l) (qenc n t'' p q) =
      if (t'' : ℕ) = ((t : ℕ) + t') % 2 then
        ((if j = k ∧ p = i ∧ q = l then (1 : ℂ) else 0) -
          (-1) ^ ((t : ℕ) * t') * (if l = i ∧ p = k ∧ q = j then 1 else 0))
      else 0 := by
  unfold QueerLieSuperalgebras.tensor
  rw [coord_qenc, basisMat_qenc, basisMat_qenc, parity_qenc, parity_qenc]
  fin_cases t <;> fin_cases t' <;> fin_cases t'' <;>
    simp [Matrix.fromBlocks_multiply, unitMat_mul] <;>
    split_ifs <;> simp_all [Fin.ext_iff, QueerLieSuperalgebras.unitMat] <;>
    split_ifs <;> simp_all

theorem qenc_inj (n : ℕ) {t t' : Fin 2} {p q p' q' : Fin n}
    (h : qenc n t p q = qenc n t' p' q') : t = t' ∧ p = p' ∧ q = q' := by
  have hv := congrArg Fin.val h
  rw [qenc_val, qenc_val] at hv
  have hp := p.isLt
  have hq := q.isLt
  have hp' := p'.isLt
  have hq' := q'.isLt
  have h1 : (p : ℕ) * n + q < n ^ 2 := by nlinarith
  have h2 : (p' : ℕ) * n + q' < n ^ 2 := by nlinarith
  have ht := t.isLt
  have ht' := t'.isLt
  have htt : (t : ℕ) = t' := by
    rcases (by omega : (t : ℕ) = 0 ∨ (t : ℕ) = 1) with a | a <;>
      rcases (by omega : (t' : ℕ) = 0 ∨ (t' : ℕ) = 1) with b | b <;> rw [a, b] at hv ⊢ <;> omega
  have hrest : (p : ℕ) * n + q = p' * n + q' := by rw [htt] at hv; omega
  have hpos : 0 < n := by omega
  have hpp : (p : ℕ) = p' := by
    have e1 : ((p : ℕ) * n + q) / n = p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hq, zero_add]
    have e2 : ((p' : ℕ) * n + q') / n = p' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hq', zero_add]
    rw [← e1, ← e2, hrest]
  refine ⟨Fin.ext htt, Fin.ext hpp, Fin.ext ?_⟩
  rw [hpp] at hrest
  omega

/-- Every index is `qenc t p q` for some parity and position. -/
theorem qenc_surj (n : ℕ) (c : Fin (2 * n ^ 2)) : ∃ t p q, qenc n t p q = c := by
  have hc := c.isLt
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hc
    · exact h
  by_cases hlt : (c : ℕ) < n ^ 2
  · refine ⟨0, ⟨c / n, ?_⟩, ⟨c % n, Nat.mod_lt _ hpos⟩, Fin.ext ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hpos]
      simpa [sq] using hlt
    · rw [qenc_val]; simp only [Fin.isValue, Fin.val_zero, zero_mul, zero_add]
      exact Nat.div_add_mod' _ _
  · refine ⟨1, ⟨(c - n ^ 2) / n, ?_⟩, ⟨(c - n ^ 2) % n, Nat.mod_lt _ hpos⟩, Fin.ext ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hpos]
      have h1 : (c : ℕ) - n ^ 2 < n ^ 2 := by omega
      simpa [sq] using h1
    · rw [qenc_val]; simp only [Fin.isValue, Fin.val_one, one_mul]
      have := Nat.div_add_mod' ((c : ℕ) - n ^ 2) n
      omega

/-- The first factor of the private monomial chosen for the output of parity `t` at `(p, q)`. -/
def qmi (n : ℕ) (m : Fin n) (t : Fin 2) (p q : Fin n) : Fin (2 * n ^ 2) :=
  if (t : ℕ) = 0 then (if p = q then qenc n 1 p p else qenc n 0 p p)
  else (if p = q then qenc n 0 p m else qenc n 0 p p)

/-- The second factor of the private monomial chosen for the output of parity `t` at `(p, q)`. -/
def qmj (n : ℕ) (m : Fin n) (t : Fin 2) (p q : Fin n) : Fin (2 * n ^ 2) :=
  if (t : ℕ) = 0 then (if p = q then qenc n 1 p p else qenc n 0 p q)
  else (if p = q then qenc n 1 m p else qenc n 1 p q)

theorem qentry (n : ℕ) (m : Fin n) (t t' : Fin 2) (p q p' q' : Fin n) (hpm : t = 1 → p = q → p ≠ m) :
    QueerLieSuperalgebras.tensor n ℂ (qmi n m t p q) (qmj n m t p q) (qenc n t' p' q') =
      if t' = t ∧ p' = p ∧ q' = q then (if t = 0 ∧ p = q then 2 else 1)
      else (if t = 1 ∧ p = q ∧ t' = 1 ∧ p' = m ∧ q' = m then -1 else 0) := by
  unfold qmi qmj
  fin_cases t <;> by_cases hpq : p = q
  · subst hpq; simp only [Fin.isValue, ↓reduceIte, qT]
    fin_cases t'
    · simp [eq_comm]
      split_ifs <;> norm_num
    · simp
  · simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, hpq, qT]
    fin_cases t' <;> simp [eq_comm, hpq]
  · subst hpq
    have hpm' := hpm rfl rfl
    simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, qT]
    fin_cases t'
    · simp
    · by_cases h1 : p' = p <;> by_cases h2 : q' = p <;> by_cases h3 : p' = m <;>
        by_cases h4 : q' = m <;> simp_all [eq_comm]
  · simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, hpq, qT]
    fin_cases t' <;> simp [eq_comm, hpq]

/-- At least `2 n^2 - 1` operations: every output except the odd diagonal corner has a private
monomial (`[E_pp, E_pq]`, `[F_pp, F_pp] = 2 E_pp`, `[E_pp, F_pq]`, `[E_pm, F_mp] = F_pp - F_mm`). -/
theorem queer_tc (n : ℕ) (hn : 2 ≤ n) :
    2 * n ^ 2 - 1 ≤ StraightLine.totalComplexity (QueerLieSuperalgebras.tensor n ℂ).bilinearPolynomial := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  set m : Fin (k + 2) := Fin.last (k + 1) with hm
  let F : Fin 2 × Fin (k + 2) × Fin (k + 2) → Fin (2 * (k + 2) ^ 2) :=
    fun x => qenc (k + 2) x.1 x.2.1 x.2.2
  have hF : Function.Surjective F := fun c => by
    obtain ⟨t, p, q, h⟩ := qenc_surj (k + 2) c
    exact ⟨(t, p, q), h⟩
  let dec := Function.surjInv hF
  have hdec : ∀ c, qenc (k + 2) (dec c).1 (dec c).2.1 (dec c).2.2 = c := fun c =>
    Function.surjInv_eq hF c
  let s : Fin (2 * (k + 2) ^ 2 - 1) → Fin (2 * (k + 2) ^ 2) := fun a => Fin.castLE (by omega) a
  have hs_last : ∀ a, s a ≠ qenc (k + 2) 1 m m := by
    intro a h
    have h1 := congrArg Fin.val h
    rw [qenc_val] at h1
    have h2 := a.isLt
    simp only [s, Fin.val_castLE, hm, Fin.val_last, Fin.isValue, Fin.val_one, one_mul] at h1
    have h3 : (k + 2) ^ 2 + (k + 1) * (k + 2) + (k + 1) = 2 * (k + 2) ^ 2 - 1 := by
      have : 1 ≤ 2 * (k + 2) ^ 2 := by nlinarith
      zify [this]
      ring
    omega
  have hpm : ∀ a, (dec (s a)).1 = 1 → (dec (s a)).2.1 = (dec (s a)).2.2 →
      (dec (s a)).2.1 ≠ m := by
    intro a h1 h2 h3
    apply hs_last a
    rw [← hdec (s a), h1, ← h2, h3]
  refine priv_le _ s (fun a => qmi (k + 2) m (dec (s a)).1 (dec (s a)).2.1 (dec (s a)).2.2)
    (fun a => qmj (k + 2) m (dec (s a)).1 (dec (s a)).2.1 (dec (s a)).2.2)
    (fun a b hab => ?_) (fun a => ?_)
  · have hne : s a ≠ s b := fun h => hab (Fin.castLE_injective _ h)
    have hpa := hpm a
    have ha := hdec (s a)
    have hb := hdec (s b)
    have hlb := hs_last b
    rw [← hb]
    generalize dec (s b) = y at hb ⊢
    generalize dec (s a) = x at ha hpa ⊢
    obtain ⟨t, p, q⟩ := x
    obtain ⟨t', p', q'⟩ := y
    dsimp only at ha hb hpa ⊢
    rw [qentry (k + 2) m t t' p q p' q' hpa]
    have h1 : ¬ (t' = t ∧ p' = p ∧ q' = q) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact hne (ha.symm.trans hb)
    have h2 : ¬ (t' = 1 ∧ p' = m ∧ q' = m) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact hlb hb.symm
    rw [ite_eq_right h1, ite_eq_right (fun h => h2 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
  · have hpa := hpm a
    have ha := hdec (s a)
    generalize dec (s a) = x at ha hpa ⊢
    obtain ⟨t, p, q⟩ := x
    dsimp only at ha hpa ⊢
    rw [← ha, qentry (k + 2) m t t p q p q hpa, ite_eq_left ⟨rfl, rfl, rfl⟩]
    split_ifs <;> norm_num

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (2 * n ^ 2 - 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.QueerLieSuperalgebras.basis n ℂ) (Catalogue.QueerLieSuperalgebras.basis n ℂ) (Catalogue.QueerLieSuperalgebras.basis n ℂ) (Catalogue.queerLieSuperbracket n ℂ)) := by
  rw [Catalogue.queerLieSuperbracket, QueerLieSuperalgebras.basis, coordinatePolynomialsIn_mul,
    StructAlg.structureTensor_basis]
  exact queer_tc n h_n

end QueerLieSuperalgebras.R004550