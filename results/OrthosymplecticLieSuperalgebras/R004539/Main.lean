import Mathlib.Basic.Complex.Basic
import Catalogue.OrthosymplecticLieSuperalgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Module

namespace OrthosymplecticLieSuperalgebras.R004539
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


section Osp

open OrthosymplecticLieSuperalgebras

theorem up_mem (n : ℕ) (x : ℕ × ℕ) :
    x ∈ upperPairs n ↔ ∃ i j, i < n ∧ j < n ∧ i ≤ j ∧ x = (i + 1, j + 1) := by
  simp only [upperPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
    exact ⟨i, j, hi, hj, hij, rfl⟩
  · rintro ⟨i, j, hi, hj, hij, rfl⟩
    exact ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩

theorem up_nodup (n : ℕ) : (upperPairs n).Nodup := by
  unfold upperPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => by simp at h; omega) ?_
    exact (List.nodup_range).filter _
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i i' hi hi' hne
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_filter, List.mem_range]
    rintro x ⟨j, -, rfl⟩ ⟨j', -, h⟩
    simp at h
    omega

theorem filter_len (n i : ℕ) : ((List.range n).filter fun j => decide (i ≤ j)).length = n - i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : i ≤ n
    · simp [h]; omega
    · simp [h]; omega

theorem sum_aux (n : ℕ) : ∀ m, m ≤ n →
    2 * ((List.range m).map (fun i => n - i)).sum + m * m = m * (2 * n + 1)
  | 0 => fun _ => by simp
  | m + 1 => fun h => by
    have ih := sum_aux n m (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h2 : n - m + m = n := by omega
    nlinarith [h2]

theorem up_len (n : ℕ) : (upperPairs n).length = tri n := by
  unfold upperPairs tri
  rw [List.length_flatMap]
  have h : (List.map (fun i => (((List.range n).filter fun j => decide (i ≤ j)).map
      fun j => (i + 1, j + 1)).length) (List.range n)) = List.map (fun i => n - i) (List.range n) := by
    refine List.map_congr_left fun i _ => ?_
    rw [List.length_map, filter_len]
  rw [h]
  have := sum_aux n n le_rfl
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  nlinarith [this]

/-- The pair at position `r` of the list of pairs. -/
def pr (n r : ℕ) : ℕ × ℕ := (upperPairs n).getD r (0, 0)

theorem pr_spec (n r : ℕ) (hr : r < tri n) : 1 ≤ (pr n r).1 ∧ (pr n r).1 ≤ (pr n r).2 ∧
    (pr n r).2 ≤ n := by
  have hl : r < (upperPairs n).length := by rw [up_len]; exact hr
  have hm : pr n r ∈ upperPairs n := by
    unfold pr
    rw [List.getD_eq_getElem (l := upperPairs n) (d := (0, 0)) hl]
    exact List.getElem_mem hl
  obtain ⟨i, j, hi, hj, hij, he⟩ := (up_mem n _).mp hm
  rw [he]
  simp only
  omega

theorem pr_inj (n r r' : ℕ) (hr : r < tri n) (hr' : r' < tri n) (h : pr n r = pr n r') : r = r' := by
  have hl : r < (upperPairs n).length := by rw [up_len]; exact hr
  have hl' : r' < (upperPairs n).length := by rw [up_len]; exact hr'
  unfold pr at h
  rw [List.getD_eq_getElem (l := upperPairs n) (d := (0, 0)) hl, List.getD_eq_getElem (l := upperPairs n) (d := (0, 0)) hl'] at h
  exact (List.Nodup.getElem_inj_iff (up_nodup n)).mp h

theorem dim_eq (n : ℕ) : n * (2 * n + 1) = n ^ 2 + 2 * tri n := by
  unfold tri
  have h2 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
  obtain ⟨k, hk⟩ := h2
  rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
  nlinarith

variable {n : ℕ}

theorem entry_eq' (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) {i j : ℕ}
    (hi : i < 2 * n + 1) (hj : j < 2 * n + 1) : entry n M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [entry, Finset.sum_eq_single ⟨i, hi⟩ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
    rw [ite_eq_right fun h => hr (Fin.ext h.1)]) (by simp)]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun s _ hs => by
    rw [ite_eq_right fun h => hs (Fin.ext h.2)]) (by simp)]
  simp

theorem bm1 (a : ℕ) (ha : a < n ^ 2) : basisMat n ℂ a =
    unitMat n ℂ (a / n + 1) (a % n + 1) - unitMat n ℂ (n + (a % n + 1)) (n + (a / n + 1)) := by
  simp only [basisMat, ha, ↓reduceIte]

theorem bm2 (a : ℕ) (h1 : n ^ 2 ≤ a) (h2 : a < n ^ 2 + tri n) : basisMat n ℂ a =
    unitMat n ℂ (pr n (a - n ^ 2)).1 (n + (pr n (a - n ^ 2)).2) +
      unitMat n ℂ (pr n (a - n ^ 2)).2 (n + (pr n (a - n ^ 2)).1) := by
  simp only [basisMat, show ¬ a < n ^ 2 by omega, h2, ↓reduceIte, pr]

theorem bm3 (a : ℕ) (h1 : n ^ 2 + tri n ≤ a) (h2 : a < n ^ 2 + 2 * tri n) : basisMat n ℂ a =
    unitMat n ℂ (n + (pr n (a - n ^ 2 - tri n)).1) (pr n (a - n ^ 2 - tri n)).2 +
      unitMat n ℂ (n + (pr n (a - n ^ 2 - tri n)).2) (pr n (a - n ^ 2 - tri n)).1 := by
  simp only [basisMat, show ¬ a < n ^ 2 by omega, show ¬ a < n ^ 2 + tri n by omega, h2,
    ↓reduceIte, pr]

theorem bm4 (a : ℕ) (h1 : n ^ 2 + 2 * tri n ≤ a) : basisMat n ℂ a =
    if a - n ^ 2 - 2 * tri n + 1 ≤ n then
      unitMat n ℂ (a - n ^ 2 - 2 * tri n + 1) 0 - unitMat n ℂ 0 (n + (a - n ^ 2 - 2 * tri n + 1))
    else unitMat n ℂ (a - n ^ 2 - 2 * tri n + 1) 0 + unitMat n ℂ 0 (a - n ^ 2 - 2 * tri n + 1 - n) := by
  simp only [basisMat, show ¬ a < n ^ 2 by omega, show ¬ a < n ^ 2 + tri n by omega,
    show ¬ a < n ^ 2 + 2 * tri n by omega, ↓reduceIte]

variable [Invertible (2 : ℂ)]

theorem cd1 (c : ℕ) (hc : c < n ^ 2) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    coord n c M = entry n M (c / n + 1) (c % n + 1) := by
  simp only [coord, hc, ↓reduceIte]

theorem cd2 (c : ℕ) (h1 : n ^ 2 ≤ c) (h2 : c < n ^ 2 + tri n)
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    coord n c M = (if (pr n (c - n ^ 2)).1 = (pr n (c - n ^ 2)).2 then ⅟2 else 1) *
      entry n M (pr n (c - n ^ 2)).1 (n + (pr n (c - n ^ 2)).2) := by
  simp only [coord, show ¬ c < n ^ 2 by omega, h2, ↓reduceIte, pr]
  congr

theorem cd3 (c : ℕ) (h1 : n ^ 2 + tri n ≤ c) (h2 : c < n ^ 2 + 2 * tri n)
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    coord n c M = (if (pr n (c - n ^ 2 - tri n)).1 = (pr n (c - n ^ 2 - tri n)).2 then ⅟2 else 1) *
      entry n M (n + (pr n (c - n ^ 2 - tri n)).1) (pr n (c - n ^ 2 - tri n)).2 := by
  simp only [coord, show ¬ c < n ^ 2 by omega, show ¬ c < n ^ 2 + tri n by omega, h2,
    ↓reduceIte, pr]
  congr

theorem cd4 (c : ℕ) (h1 : n ^ 2 + 2 * tri n ≤ c) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    coord n c M = entry n M (c - n ^ 2 - 2 * tri n + 1) 0 := by
  simp only [coord, show ¬ c < n ^ 2 by omega, show ¬ c < n ^ 2 + tri n by omega,
    show ¬ c < n ^ 2 + 2 * tri n by omega, ↓reduceIte]

omit [Invertible (2 : ℂ)] in
theorem unit_at (a b i j : ℕ) (hi : i < 2 * n + 1) (hj : j < 2 * n + 1) :
    entry n (unitMat n ℂ a b) i j = if i = a ∧ j = b then 1 else 0 := by
  rw [entry_eq' _ hi hj]
  simp [unitMat]

omit [Invertible (2 : ℂ)] in
theorem entry_add (M M' : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (i j : ℕ)
    (hi : i < 2 * n + 1) (hj : j < 2 * n + 1) : entry n (M + M') i j = entry n M i j + entry n M' i j := by
  rw [entry_eq' _ hi hj, entry_eq' _ hi hj, entry_eq' _ hi hj, Matrix.add_apply]

omit [Invertible (2 : ℂ)] in
theorem entry_sub (M M' : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (i j : ℕ)
    (hi : i < 2 * n + 1) (hj : j < 2 * n + 1) : entry n (M - M') i j = entry n M i j - entry n M' i j := by
  rw [entry_eq' _ hi hj, entry_eq' _ hi hj, entry_eq' _ hi hj, Matrix.sub_apply]

omit [Invertible (2 : ℂ)] in
theorem r1_dec (c : ℕ) (hc : c < n ^ 2) : 1 ≤ c / n + 1 ∧ c / n + 1 ≤ n ∧ 1 ≤ c % n + 1 ∧
    c % n + 1 ≤ n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hc
    · exact h
  have h1 : c / n < n := by rw [Nat.div_lt_iff_lt_mul hn]; nlinarith
  have h2 : c % n < n := Nat.mod_lt _ hn
  exact ⟨Nat.le_add_left _ _, h1, Nat.le_add_left _ _, h2⟩

omit [Invertible (2 : ℂ)] in
theorem r1_inj (c c' : ℕ) (h1 : c / n = c' / n) (h2 : c % n = c' % n) : c = c' := by
  rw [← Nat.div_add_mod c n, ← Nat.div_add_mod c' n, h1, h2]

omit [Invertible (2 : ℂ)] in
/-- The entry of a basis matrix at a position `(r, s)` with `1 ≤ r ≤ n` and `1 ≤ s ≤ n`. -/
theorem bm_at_A (c : ℕ) (r s : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ n)
    (hs1 : 1 ≤ s) (hs : s ≤ n) :
    entry n (basisMat n ℂ c) r s = if c < n ^ 2 ∧ r = c / n + 1 ∧ s = c % n + 1 then 1 else 0 := by
  have hr' : r < 2 * n + 1 := by omega
  have hs' : s < 2 * n + 1 := by omega
  by_cases h1 : c < n ^ 2
  · rw [bm1 c h1, entry_sub _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs']
    have := r1_dec c h1
    have h0 : (if r = n + (c % n + 1) ∧ s = n + (c / n + 1) then (1 : ℂ) else 0) = 0 :=
      ite_eq_right (fun h => by omega)
    rw [h0, sub_zero]
    simp only [h1, true_and]
  · rw [ite_eq_right (fun h => h1 h.1)]
    by_cases h2 : c < n ^ 2 + tri n
    · have := pr_spec n (c - n ^ 2) (by omega)
      rw [bm2 c (by omega) h2, entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
        unit_at _ _ _ _ hr' hs', ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => by omega), add_zero]
    · by_cases h3 : c < n ^ 2 + 2 * tri n
      · have := pr_spec n (c - n ^ 2 - tri n) (by omega)
        rw [bm3 c (by omega) h3, entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
          unit_at _ _ _ _ hr' hs', ite_eq_right (fun h => by omega),
          ite_eq_right (fun h => by omega), add_zero]
      · rw [bm4 c (by omega)]
        split_ifs with h4
        · rw [entry_sub _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
            ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), sub_zero]
        · rw [entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
            ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero]

omit [Invertible (2 : ℂ)] in
theorem bm_at_B (c : ℕ) (r s : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n) :
    entry n (basisMat n ℂ c) r (n + s) =
      if n ^ 2 ≤ c ∧ c < n ^ 2 + tri n then
        (if r = (pr n (c - n ^ 2)).1 ∧ s = (pr n (c - n ^ 2)).2 then 1 else 0) +
          (if r = (pr n (c - n ^ 2)).2 ∧ s = (pr n (c - n ^ 2)).1 then 1 else 0)
      else 0 := by
  have hr' : r < 2 * n + 1 := by omega
  have hs' : n + s < 2 * n + 1 := by omega
  by_cases h1 : c < n ^ 2
  · have := r1_dec c h1
    rw [bm1 c h1, entry_sub _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
      ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), sub_zero,
      ite_eq_right (fun h => by omega)]
  · by_cases h2 : c < n ^ 2 + tri n
    · have := pr_spec n (c - n ^ 2) (by omega)
      rw [bm2 c (by omega) h2, entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
        unit_at _ _ _ _ hr' hs']
      simp only [show (n ^ 2 ≤ c ∧ c < n ^ 2 + tri n) from ⟨by omega, h2⟩, and_self, ↓reduceIte,
        Nat.add_left_cancel_iff]
    · rw [ite_eq_right (fun h => h2 h.2)]
      by_cases h3 : c < n ^ 2 + 2 * tri n
      · have := pr_spec n (c - n ^ 2 - tri n) (by omega)
        rw [bm3 c (by omega) h3, entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
          unit_at _ _ _ _ hr' hs', ite_eq_right (fun h => by omega),
          ite_eq_right (fun h => by omega), add_zero]
      · rw [bm4 c (by omega)]
        split_ifs with h4
        · rw [entry_sub _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
            ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), sub_zero]
        · rw [entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
            ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero]

omit [Invertible (2 : ℂ)] in
theorem bm_at_C (c : ℕ) (r s : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n) :
    entry n (basisMat n ℂ c) (n + r) s =
      if n ^ 2 + tri n ≤ c ∧ c < n ^ 2 + 2 * tri n then
        (if r = (pr n (c - n ^ 2 - tri n)).1 ∧ s = (pr n (c - n ^ 2 - tri n)).2 then 1 else 0) +
          (if r = (pr n (c - n ^ 2 - tri n)).2 ∧ s = (pr n (c - n ^ 2 - tri n)).1 then 1 else 0)
      else 0 := by
  have hr' : n + r < 2 * n + 1 := by omega
  have hs' : s < 2 * n + 1 := by omega
  by_cases h1 : c < n ^ 2
  · have := r1_dec c h1
    rw [bm1 c h1, entry_sub _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
      ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), sub_zero,
      ite_eq_right (fun h => by omega)]
  · by_cases h2 : c < n ^ 2 + tri n
    · have := pr_spec n (c - n ^ 2) (by omega)
      rw [bm2 c (by omega) h2, entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
        unit_at _ _ _ _ hr' hs', ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => by omega), add_zero, ite_eq_right (fun h => by omega)]
    · by_cases h3 : c < n ^ 2 + 2 * tri n
      · have := pr_spec n (c - n ^ 2 - tri n) (by omega)
        rw [bm3 c (by omega) h3, entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
          unit_at _ _ _ _ hr' hs']
        simp only [show (n ^ 2 + tri n ≤ c ∧ c < n ^ 2 + 2 * tri n) from ⟨by omega, h3⟩, and_self,
          ↓reduceIte, Nat.add_left_cancel_iff]
      · rw [ite_eq_right (fun h => h3 h.2), bm4 c (by omega)]
        split_ifs with h4
        · rw [entry_sub _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
            ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), sub_zero]
        · rw [entry_add _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs', unit_at _ _ _ _ hr' hs',
            ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero]

omit [Invertible (2 : ℂ)] in
theorem bm_at_D (c : ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2 * n) :
    entry n (basisMat n ℂ c) k 0 =
      if n ^ 2 + 2 * tri n ≤ c ∧ k = c - n ^ 2 - 2 * tri n + 1 then 1 else 0 := by
  have hk' : k < 2 * n + 1 := by omega
  have h0 : (0 : ℕ) < 2 * n + 1 := by omega
  by_cases h1 : c < n ^ 2
  · have := r1_dec c h1
    rw [bm1 c h1, entry_sub _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0,
      ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), sub_zero,
      ite_eq_right (fun h => by omega)]
  · by_cases h2 : c < n ^ 2 + tri n
    · have := pr_spec n (c - n ^ 2) (by omega)
      rw [bm2 c (by omega) h2, entry_add _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0,
        unit_at _ _ _ _ hk' h0, ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => by omega), add_zero, ite_eq_right (fun h => by omega)]
    · by_cases h3 : c < n ^ 2 + 2 * tri n
      · have := pr_spec n (c - n ^ 2 - tri n) (by omega)
        rw [bm3 c (by omega) h3, entry_add _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0,
          unit_at _ _ _ _ hk' h0, ite_eq_right (fun h => by omega),
          ite_eq_right (fun h => by omega), add_zero, ite_eq_right (fun h => by omega)]
      · rw [bm4 c (by omega)]
        split_ifs with h4 h5 h5
        · rw [entry_sub _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0,
            ite_eq_left ⟨h5.2, rfl⟩, ite_eq_right (fun h => by omega), sub_zero]
        · rw [entry_sub _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0,
            ite_eq_right (fun h => h5 ⟨by omega, h.1⟩), ite_eq_right (fun h => by omega), sub_zero]
        · rw [entry_add _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0,
            ite_eq_left ⟨h5.2, rfl⟩, ite_eq_right (fun h => by omega), add_zero]
        · rw [entry_add _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0, unit_at _ _ _ _ hk' h0,
            ite_eq_right (fun h => h5 ⟨by omega, h.1⟩), ite_eq_right (fun h => by omega), add_zero]

/-- The coordinates of the basis matrices are the Kronecker delta. -/
theorem dual (c c' : ℕ) (hc' : c' < n ^ 2 + 2 * tri n + 2 * n) :
    coord n c' (basisMat n ℂ c) = if c' = c then 1 else 0 := by
  by_cases h1 : c' < n ^ 2
  · have hd := r1_dec c' h1
    rw [cd1 c' h1, bm_at_A c _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2]
    by_cases hcc : c' = c
    · subst hcc
      simp [h1]
    · rw [ite_eq_right hcc, ite_eq_right]
      rintro ⟨_, h2, h3⟩
      exact hcc (r1_inj (n := n) c' c (by omega) (by omega))
  · by_cases h2 : c' < n ^ 2 + tri n
    · have hp := pr_spec n (c' - n ^ 2) (by omega)
      rw [cd2 c' (by omega) h2, bm_at_B c _ _ hp.1 (by omega) (by omega) hp.2.2]
      by_cases hcc : c' = c
      · subst hcc
        simp only [show (n ^ 2 ≤ c' ∧ c' < n ^ 2 + tri n) from ⟨by omega, h2⟩, and_self,
          ↓reduceIte]
        by_cases hpq : (pr n (c' - n ^ 2)).1 = (pr n (c' - n ^ 2)).2
        · norm_num [hpq]
        · norm_num [hpq, Ne.symm hpq]
      · rw [ite_eq_right hcc]
        by_cases hreg : n ^ 2 ≤ c ∧ c < n ^ 2 + tri n
        · have hq := pr_spec n (c - n ^ 2) (by omega)
          have hne : pr n (c' - n ^ 2) ≠ pr n (c - n ^ 2) := fun h => hcc (by
            have := pr_inj n _ _ (by omega) (by omega) h
            omega)
          rw [ite_eq_left hreg]
          apply mul_eq_zero_of_right
          split_ifs with ha hb hb
          · exact absurd (Prod.ext ha.1 ha.2) hne
          · exact absurd (Prod.ext ha.1 ha.2) hne
          · exact absurd (Prod.ext (by omega) (by omega)) hne
          · simp
        · rw [ite_eq_right hreg, mul_zero]
    · by_cases h3 : c' < n ^ 2 + 2 * tri n
      · have hp := pr_spec n (c' - n ^ 2 - tri n) (by omega)
        rw [cd3 c' (by omega) h3, bm_at_C c _ _ hp.1 (by omega) (by omega) hp.2.2]
        by_cases hcc : c' = c
        · subst hcc
          simp only [show (n ^ 2 + tri n ≤ c' ∧ c' < n ^ 2 + 2 * tri n) from ⟨by omega, h3⟩,
            and_self, ↓reduceIte]
          by_cases hpq : (pr n (c' - n ^ 2 - tri n)).1 = (pr n (c' - n ^ 2 - tri n)).2
          · norm_num [hpq]
          · norm_num [hpq, Ne.symm hpq]
        · rw [ite_eq_right hcc]
          by_cases hreg : n ^ 2 + tri n ≤ c ∧ c < n ^ 2 + 2 * tri n
          · have hq := pr_spec n (c - n ^ 2 - tri n) (by omega)
            have hne : pr n (c' - n ^ 2 - tri n) ≠ pr n (c - n ^ 2 - tri n) := fun h => hcc (by
              have := pr_inj n _ _ (by omega) (by omega) h
              omega)
            rw [ite_eq_left hreg]
            apply mul_eq_zero_of_right
            split_ifs with ha hb hb
            · exact absurd (Prod.ext ha.1 ha.2) hne
            · exact absurd (Prod.ext ha.1 ha.2) hne
            · exact absurd (Prod.ext (by omega) (by omega)) hne
            · simp
          · rw [ite_eq_right hreg, mul_zero]
      · rw [cd4 c' (by omega), bm_at_D c _ (by omega) (by omega)]
        by_cases hcc : c' = c
        · subst hcc
          rw [ite_eq_left ⟨by omega, rfl⟩, ite_eq_left rfl]
        · rw [ite_eq_right hcc, ite_eq_right]
          rintro ⟨h4, h5⟩
          omega

omit [Invertible (2 : ℂ)] in
theorem entry_smul (w : ℂ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (i j : ℕ) :
    entry n (w • M) i j = w * entry n M i j := by
  simp only [entry, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

theorem coord_smul (c : ℕ) (w : ℂ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    coord n c (w • M) = w * coord n c M := by
  unfold coord
  split_ifs <;> simp only [entry_smul] <;> ring

/-- The diagonal matrix `E_{ii} - E_{n+i,n+i}`. -/
def hmat (n i : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  unitMat n ℂ i i - unitMat n ℂ (n + i) (n + i)

/-- The eigenvalue of `E_{ii} - E_{n+i,n+i}` on the row or column `a`. -/
def eps (n i a : ℕ) : ℂ := (if i = a then 1 else 0) - (if n + i = a then 1 else 0)

omit [Invertible (2 : ℂ)] in
theorem um_mul (a b c d : ℕ) (hb : b < 2 * n + 1) :
    unitMat n ℂ a b * unitMat n ℂ c d = if b = c then unitMat n ℂ a d else 0 := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨b, hb⟩ (fun t _ ht => by
    simp only [unitMat]
    rw [ite_eq_right (fun h => ht (Fin.ext h.2)), zero_mul]) (by simp)]
  by_cases h : b = c
  · subst h
    simp only [unitMat, and_true, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp_all
  · simp [unitMat, h]

set_option linter.unusedSimpArgs false in
omit [Invertible (2 : ℂ)] in
theorem h_mul (i a b : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n) :
    hmat n i * unitMat n ℂ a b = eps n i a • unitMat n ℂ a b := by
  rw [hmat, sub_mul, um_mul _ _ _ _ (by omega), um_mul _ _ _ _ (by omega), eps]
  have hn0 : n ≠ 0 := by omega
  by_cases h1 : i = a
  · subst h1
    simp [hn0]
  · by_cases h2 : n + i = a
    · subst h2
      simp [h1, hn0]
    · simp [h1, h2]

set_option linter.unusedSimpArgs false in
omit [Invertible (2 : ℂ)] in
theorem mul_h (i a b : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n) (hb : b < 2 * n + 1) :
    unitMat n ℂ a b * hmat n i = eps n i b • unitMat n ℂ a b := by
  rw [hmat, mul_sub, um_mul _ _ _ _ hb, um_mul _ _ _ _ hb, eps]
  have hn0 : n ≠ 0 := by omega
  by_cases h1 : i = b
  · subst h1
    simp [hn0]
  · by_cases h2 : n + i = b
    · subst h2
      simp [h1, hn0]
    · rw [ite_eq_right (fun h : b = i => h1 h.symm), ite_eq_right (fun h : b = n + i => h2 h.symm),
        ite_eq_right h1, ite_eq_right h2]
      simp

set_option linter.unusedSimpArgs false in
omit [Invertible (2 : ℂ)] in
theorem eps_self (p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : eps n p p = 1 := by
  simp [eps, show n ≠ 0 by omega, show ¬ (n + p = p) by omega]

set_option linter.unusedSimpArgs false in
omit [Invertible (2 : ℂ)] in
theorem eps_lo (p a : ℕ) (hp : 1 ≤ p) (ha : a ≤ n) (hne : p ≠ a) : eps n p a = 0 := by
  simp [eps, hne, show ¬ (n + p = a) by omega]

set_option linter.unusedSimpArgs false in
omit [Invertible (2 : ℂ)] in
theorem eps_hi_self (p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : eps n p (n + p) = -1 := by
  simp [eps, show n ≠ 0 by omega, show ¬ (p = n + p) by omega]

set_option linter.unusedSimpArgs false in
omit [Invertible (2 : ℂ)] in
theorem eps_hi (p q : ℕ) (hp : p ≤ n) (hq : 1 ≤ q) (hne : p ≠ q) : eps n p (n + q) = 0 := by
  simp [eps, hne, show ¬ (p = n + q) by omega, show ¬ (n + p = n + q) by omega]

set_option linter.unusedSimpArgs false in
omit [Invertible (2 : ℂ)] in
theorem eps_zero (p : ℕ) (hp : 1 ≤ p) : eps n p 0 = 0 := by
  simp [eps, show ¬ (p = 0) by omega, show ¬ (n + p = 0) by omega, show p ≠ 0 by omega]

omit [Invertible (2 : ℂ)] in
theorem bm_h (m : ℕ) (hm : m < n) :
    n * m + m < n ^ 2 ∧ basisMat n ℂ (n * m + m) = hmat n (m + 1) := by
  have hn : 0 < n := by omega
  have hd : (n * m + m) / n = m := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hm, add_zero]
  have hmod : (n * m + m) % n = m := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hlt : n * m + m < n ^ 2 := by
    have h1 := Nat.mul_le_mul_left n (show m + 1 ≤ n by omega)
    rw [mul_add, mul_one] at h1
    rw [sq]
    omega
  refine ⟨hlt, ?_⟩
  rw [bm1 _ hlt, hd, hmod, hmat]

omit [Invertible (2 : ℂ)] in
theorem pair_exists (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ n) :
    ∃ r, r < tri n ∧ pr n r = (p, q) := by
  have hm : (p, q) ∈ upperPairs n :=
    (up_mem n _).mpr ⟨p - 1, q - 1, by omega, by omega, by omega, by
      rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel (by omega)]⟩
  obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨r, by rw [← up_len]; exact hr, ?_⟩
  unfold pr
  rw [List.getD_eq_getElem (l := upperPairs n) (d := (0, 0)) hr, he]

omit [Invertible (2 : ℂ)] in
theorem h_exists (p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    ∃ a, a < n ^ 2 ∧ basisMat n ℂ a = hmat n p := by
  obtain ⟨h1, h2⟩ := bm_h (n := n) (p - 1) (by omega)
  rw [Nat.sub_add_cancel hp] at h2
  exact ⟨_, h1, h2⟩

omit [Invertible (2 : ℂ)] in
/-- Every basis element is, up to a nonzero scalar, the commutator of an even basis element with
another basis element. -/
theorem key (c : ℕ) (hc : c < n ^ 2 + 2 * tri n + 2 * n) :
    ∃ a b : ℕ, ∃ w : ℂ, a < n ^ 2 + 2 * tri n ∧ b < n ^ 2 + 2 * tri n + 2 * n ∧ w ≠ 0 ∧
      basisMat n ℂ a * basisMat n ℂ b - basisMat n ℂ b * basisMat n ℂ a = w • basisMat n ℂ c := by
  by_cases h1 : c < n ^ 2
  · have hd := r1_dec c h1
    by_cases hpq : c / n = c % n
    · obtain ⟨r, hr, hpr⟩ := pair_exists (n := n) (c / n + 1) (c / n + 1) (by omega) le_rfl hd.2.1
      refine ⟨n ^ 2 + r, n ^ 2 + tri n + r, 4, by omega, by omega, by norm_num, ?_⟩
      rw [bm2 _ (by omega) (by omega), bm3 _ (by omega) (by omega), bm1 c h1,
        show n ^ 2 + r - n ^ 2 = r by omega, show n ^ 2 + tri n + r - n ^ 2 - tri n = r by omega,
        hpr, ← hpq]
      have h12 : unitMat n ℂ (c / n + 1) (n + (c / n + 1)) *
          unitMat n ℂ (n + (c / n + 1)) (c / n + 1) = unitMat n ℂ (c / n + 1) (c / n + 1) := by
        rw [um_mul _ _ _ _ (by omega), ite_eq_left rfl]
      have h21 : unitMat n ℂ (n + (c / n + 1)) (c / n + 1) *
          unitMat n ℂ (c / n + 1) (n + (c / n + 1)) =
            unitMat n ℂ (n + (c / n + 1)) (n + (c / n + 1)) := by
        rw [um_mul _ _ _ _ (by omega), ite_eq_left rfl]
      simp only [add_mul, mul_add, h12, h21]
      module
    · obtain ⟨ha, hha⟩ := bm_h (n := n) (c / n) (by omega)
      refine ⟨n * (c / n) + c / n, c, 1, by omega, by omega, one_ne_zero, ?_⟩
      rw [hha, bm1 c h1, mul_sub, sub_mul, h_mul _ _ _ (by omega) (by omega),
        h_mul _ _ _ (by omega) (by omega), mul_h _ _ _ (by omega) (by omega) (by omega),
        mul_h _ _ _ (by omega) (by omega) (by omega), eps_self _ (by omega) (by omega),
        eps_hi_self _ (by omega) (by omega), eps_lo (c / n + 1) (c % n + 1) (by omega) (by omega)
          (by omega), eps_hi (c / n + 1) (c % n + 1) (by omega) (by omega) (by omega)]
      module
  · by_cases h2 : c < n ^ 2 + tri n
    · have hP := pr_spec n (c - n ^ 2) (by omega)
      have hbc := bm2 (n := n) c (by omega) h2
      generalize pr n (c - n ^ 2) = P at hP hbc
      obtain ⟨p, q⟩ := P
      simp only at hP hbc
      obtain ⟨a, ha, hha⟩ := h_exists (n := n) p hP.1 (by omega)
      by_cases hpq : p = q
      · subst hpq
        refine ⟨a, c, 2, by omega, by omega, two_ne_zero, ?_⟩
        rw [hha, hbc, mul_add, add_mul, h_mul _ _ _ hP.1 (by omega),
          mul_h _ _ _ hP.1 (by omega) (by omega), eps_self _ hP.1 (by omega),
          eps_hi_self _ hP.1 (by omega)]
        module
      · refine ⟨a, c, 1, by omega, by omega, one_ne_zero, ?_⟩
        rw [hha, hbc, mul_add, add_mul, h_mul _ _ _ hP.1 (by omega), h_mul _ _ _ hP.1 (by omega),
          mul_h _ _ _ hP.1 (by omega) (by omega), mul_h _ _ _ hP.1 (by omega) (by omega),
          eps_self _ hP.1 (by omega), eps_hi_self _ hP.1 (by omega),
          eps_lo p q hP.1 (by omega) hpq, eps_hi p q (by omega) (by omega) hpq]
        module
    · by_cases h3 : c < n ^ 2 + 2 * tri n
      · have hP := pr_spec n (c - n ^ 2 - tri n) (by omega)
        have hbc := bm3 (n := n) c (by omega) h3
        generalize pr n (c - n ^ 2 - tri n) = P at hP hbc
        obtain ⟨p, q⟩ := P
        simp only at hP hbc
        obtain ⟨a, ha, hha⟩ := h_exists (n := n) p hP.1 (by omega)
        by_cases hpq : p = q
        · subst hpq
          refine ⟨a, c, -2, by omega, by omega, by norm_num, ?_⟩
          rw [hha, hbc, mul_add, add_mul, h_mul _ _ _ hP.1 (by omega),
            mul_h _ _ _ hP.1 (by omega) (by omega), eps_self _ hP.1 (by omega),
            eps_hi_self _ hP.1 (by omega)]
          module
        · refine ⟨a, c, -1, by omega, by omega, by norm_num, ?_⟩
          rw [hha, hbc, mul_add, add_mul, h_mul _ _ _ hP.1 (by omega), h_mul _ _ _ hP.1 (by omega),
            mul_h _ _ _ hP.1 (by omega) (by omega), mul_h _ _ _ hP.1 (by omega) (by omega),
            eps_self _ hP.1 (by omega), eps_hi_self _ hP.1 (by omega),
            eps_lo p q hP.1 (by omega) hpq, eps_hi p q (by omega) (by omega) hpq]
          module
      · have hbc := bm4 (n := n) c (by omega)
        have hk1 : 1 ≤ c - n ^ 2 - 2 * tri n + 1 := by omega
        have hk2 : c - n ^ 2 - 2 * tri n + 1 ≤ 2 * n := by omega
        generalize c - n ^ 2 - 2 * tri n + 1 = k at hk1 hk2 hbc
        by_cases hkn : k ≤ n
        · rw [ite_eq_left hkn] at hbc
          obtain ⟨a, ha, hha⟩ := h_exists (n := n) k hk1 hkn
          refine ⟨a, c, 1, by omega, by omega, one_ne_zero, ?_⟩
          rw [hha, hbc, mul_sub, sub_mul, h_mul _ _ _ hk1 hkn, h_mul _ _ _ hk1 hkn,
            mul_h _ _ _ hk1 hkn (by omega), mul_h _ _ _ hk1 hkn (by omega), eps_self _ hk1 hkn,
            eps_hi_self _ hk1 hkn, eps_zero _ hk1]
          module
        · rw [ite_eq_right hkn] at hbc
          obtain ⟨l, rfl⟩ : ∃ l, k = n + l := ⟨k - n, by omega⟩
          rw [Nat.add_sub_cancel_left] at hbc
          obtain ⟨a, ha, hha⟩ := h_exists (n := n) l (by omega) (by omega)
          refine ⟨a, c, -1, by omega, by omega, by norm_num, ?_⟩
          rw [hha, hbc, mul_add, add_mul, h_mul _ _ _ (by omega) (by omega),
            h_mul _ _ _ (by omega) (by omega), mul_h _ _ _ (by omega) (by omega) (by omega),
            mul_h _ _ _ (by omega) (by omega) (by omega), eps_self _ (by omega) (by omega),
            eps_hi_self _ (by omega) (by omega), eps_zero _ (by omega)]
          module


end Osp

open OrthosymplecticLieSuperalgebras in
theorem tensor_eq {n : ℕ} [Invertible (2 : ℂ)] (a b c' : Fin (n * (2 * n + 1) + 2 * n))
    (ha : (a : ℕ) < n ^ 2 + 2 * tri n) :
    OrthosymplecticLieSuperalgebras.tensor n ℂ a b c' =
      coord n c' (basisMat n ℂ a * basisMat n ℂ b - basisMat n ℂ b * basisMat n ℂ a) := by
  have hp : parity n a = 0 := by
    simp only [parity]
    exact ite_eq_right (by omega)
  simp only [OrthosymplecticLieSuperalgebras.tensor, hp, zero_mul, pow_zero, one_smul]

theorem main (n : ℕ) [Invertible (2 : ℂ)] (h_n : 2 ≤ n) :
    (2 * n ^ 2 + 3 * n) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.OrthosymplecticLieSuperalgebras.basis n ℂ) (Catalogue.OrthosymplecticLieSuperalgebras.basis n ℂ) (Catalogue.OrthosymplecticLieSuperalgebras.basis n ℂ) (Catalogue.orthosymplecticLieSuperbracket n ℂ)) := by
  rw [Catalogue.orthosymplecticLieSuperbracket, OrthosymplecticLieSuperalgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  have hd := dim_eq n
  have hk : ∀ c : Fin (n * (2 * n + 1) + 2 * n), ∃ a b : Fin (n * (2 * n + 1) + 2 * n), ∃ w : ℂ,
      w ≠ 0 ∧ ∀ c' : Fin (n * (2 * n + 1) + 2 * n),
        OrthosymplecticLieSuperalgebras.tensor n ℂ a b c' = w * if c' = c then 1 else 0 := by
    intro c
    obtain ⟨a, b, w, ha, hb, hw, he⟩ := key (n := n) c (by omega)
    refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, w, hw, fun c' => ?_⟩
    rw [tensor_eq _ _ _ ha]
    dsimp only
    rw [he, coord_smul, dual _ _ (by omega)]
    simp only [Fin.ext_iff]
  choose fa fb fw hw he using hk
  have h := priv_le (OrthosymplecticLieSuperalgebras.tensor n ℂ) id fa fb
    (fun x y hxy => by rw [he, ite_eq_right (fun h => hxy h.symm), mul_zero])
    (fun x => by rw [he, id, ite_eq_left rfl, mul_one]; exact hw x)
  have h2 : 2 * n ^ 2 + 3 * n = n * (2 * n + 1) + 2 * n := by ring
  rw [h2]
  exact h

end OrthosymplecticLieSuperalgebras.R004539