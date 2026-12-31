import Catalogue.JordanSuperalgebrasOfSuperforms
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the Jordan superalgebra `J(V, f)` of a superform on `ℂ^m ⊕ ℂ^{2n}`, `n ≥ 1`, has
border rank at least `m + 2n + 3`, two more than its dimension. Restrict the first mode to the
coordinates of `e`, `y_1`, `y_{n+1}`. The Koszul flattening of degree `1` of the restriction has a
`(2d + 3) × (2d + 3)` submatrix, `d := 1 + m + 2n`, which is block triangular with diagonal entries
`±1` except for one `3 × 3` block of determinant `2`, coming from `y_1 y_{n+1} = e = -y_{n+1} y_1`;
its inverse is integral up to the factor `2`, which gives `2d + 3 ≤ 2 r` for the border rank `r`. -/

namespace JordanSuperalgebrasOfSuperforms.R004464
open OpenTanuki Catalogue

/-- The superform on basis indices, over `ℤ`. -/
def formZ (m n a b : ℕ) : ℤ :=
  if 1 ≤ a ∧ a ≤ m ∧ 1 ≤ b ∧ b ≤ m then (if a = b then 1 else 0)
  else if m < a ∧ m < b then
    (if b - m = a - m + n ∧ a - m ≤ n then 1 else if a - m = b - m + n ∧ b - m ≤ n then -1 else 0)
  else 0

/-- The structure constants of `J(V, f)` on indices, over `ℤ`. -/
def tzN (m n a b c : ℕ) : ℤ :=
  if a = 0 then (if c = b then 1 else 0) else if b = 0 then (if c = a then 1 else 0)
  else if c = 0 then formZ m n a b else 0

/-- The structure constants of `J(V, f)` over `ℤ`. -/
def Tz (m n : ℕ) : Tensor (1 + m + 2 * n) (1 + m + 2 * n) (1 + m + 2 * n) ℤ := fun a b c => tzN m n a b c

theorem tensor_cast (m n : ℕ) : JordanSuperalgebrasOfSuperforms.tensor m n ℂ =
    fun a b c => ((Tz m n a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [JordanSuperalgebrasOfSuperforms.tensor, JordanSuperalgebrasOfSuperforms.form, Tz, tzN, formZ,
    Fin.ext_iff]
  split_ifs <;> simp

/-- The restricted coordinates: `e`, `y_1`, `y_{n+1}`. -/
def sI (m n v : ℕ) : ℕ := if v = 0 then 0 else if v = 1 then m + 1 else m + 1 + n

/-- The restriction of the first mode to `e`, `y_1`, `y_{n+1}`. -/
def Msel (m n : ℕ) : Fin 3 → Fin (1 + m + 2 * n) → ℤ := fun v x => if (x : ℕ) = sI m n v then 1 else 0

theorem msel_sum (m n : ℕ) (hn : 1 ≤ n) (v : Fin 3) (b c : Fin (1 + m + 2 * n)) :
    ∑ x, Msel m n v x * Tz m n x b c = tzN m n (sI m n v) b c := by
  have hv := v.isLt
  have hs : sI m n v < 1 + m + 2 * n := by unfold sI; split_ifs <;> omega
  rw [Finset.sum_eq_single ⟨sI m n v, hs⟩]
  · simp [Msel, Tz]
  · intro x _ hx
    simp only [Msel]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h; exact hx (Fin.ext h))), zero_mul]
  · simp

/-- The restricted index of the row of the `t`-th entry of the minor. -/
def rI (m n t : ℕ) : ℕ :=
  if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1 else if t = 3 then 2 else if t = 4 then 0
  else if t = 5 then 1 else if t = 6 then 2 else if t < 7 + (m + 2 * n - 1) then 1 else 2

/-- The second index of the row of the `t`-th entry of the minor. -/
def rB (m n t : ℕ) : ℕ :=
  if t = 0 then m + 1 + n else if t = 1 then m + 1 else if t = 2 then 0 else if t = 3 then 0
  else if t = 4 then 0 else if t = 5 then m + 1 else if t = 6 then m + 1 + n
  else if t < 7 + (m + 2 * n - 1) then (if t - 7 + 1 < m + 1 then t - 7 + 1 else t - 7 + 2)
  else (if t - (7 + (m + 2 * n - 1)) + 1 < m + 1 + n then t - (7 + (m + 2 * n - 1)) + 1
    else t - (7 + (m + 2 * n - 1)) + 2)

/-- The first index of the column of the `t`-th entry of the minor. -/
def cU (t : ℕ) : ℕ := if t = 2 ∨ t = 3 ∨ t = 5 then 1 else 0

/-- The second index of the column of the `t`-th entry of the minor. -/
def cV (m n t : ℕ) : ℕ :=
  if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 2 else if t = 3 then 2 else if t = 4 then 1
  else if t = 5 then 2 else if t = 6 then 2 else if t < 7 + (m + 2 * n - 1) then 1 else 2

/-- The output index of the column of the `t`-th entry of the minor. -/
def cC (m n t : ℕ) : ℕ :=
  if t = 0 then 0 else if t = 1 then 0 else if t = 2 then m + 1 + n else if t = 3 then m + 1
  else if t = 4 then m + 1 else if t = 5 then 0 else if t = 6 then m + 1 + n else rB m n t

/-- The entries of the `7 × 7` corner of the minor. -/
def k7 (x z : ℕ) : ℤ :=
  if x = 0 ∧ z = 0 then 1 else if x = 1 ∧ z = 1 then -1 else if x = 2 ∧ z = 0 then -1
  else if x = 2 ∧ z = 2 then 1 else if x = 3 ∧ z = 1 then -1 else if x = 3 ∧ z = 3 then -1
  else if x = 4 ∧ z = 4 then 1 else if x = 4 ∧ z = 6 then 1 else if x = 5 ∧ z = 4 then -1
  else if x = 5 ∧ z = 5 then -1 else if x = 6 ∧ z = 5 then -1 else if x = 6 ∧ z = 6 then -1 else 0

/-- The entries of the minor. -/
def Kv (x z : ℕ) : ℤ := if x < 7 ∧ z < 7 then k7 x z else if x = z then -1 else 0

/-- An entry of the Koszul flattening of the restriction, in coordinates. -/
def ev (m n i b u v c : ℕ) : ℤ :=
  (if i = u then tzN m n (sI m n v) b c else 0) - (if i = v then tzN m n (sI m n u) b c else 0)

theorem t0 (m n b c : ℕ) : tzN m n (sI m n 0) b c = if c = b then 1 else 0 := by
  simp [tzN, sI]

theorem t1 (m n b c : ℕ) (hn : 1 ≤ n) : tzN m n (sI m n 1) b c =
    if b = 0 then (if c = m + 1 then 1 else 0) else if c = 0 then (if b = m + 1 + n then 1 else 0) else 0 := by
  simp only [tzN, sI, formZ]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem t2 (m n b c : ℕ) (hn : 1 ≤ n) : tzN m n (sI m n 2) b c =
    if b = 0 then (if c = m + 1 + n then 1 else 0) else if c = 0 then (if b = m + 1 then -1 else 0) else 0 := by
  simp only [tzN, sI, formZ]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The second index of a row of the `(1, ·)` and `(2, ·)` families. -/
def fam (m n t : ℕ) : ℕ :=
  if t < 7 + (m + 2 * n - 1) then (if t - 7 + 1 < m + 1 then t - 7 + 1 else t - 7 + 2)
  else (if t - (7 + (m + 2 * n - 1)) + 1 < m + 1 + n then t - (7 + (m + 2 * n - 1)) + 1
    else t - (7 + (m + 2 * n - 1)) + 2)

theorem ge7 (m n t : ℕ) (h : 7 ≤ t) :
    rI m n t = (if t < 7 + (m + 2 * n - 1) then 1 else 2) ∧ rB m n t = fam m n t ∧ cU t = 0 ∧
      cV m n t = (if t < 7 + (m + 2 * n - 1) then 1 else 2) ∧ cC m n t = fam m n t := by
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  have h2 : t ≠ 2 := by omega
  have h3 : t ≠ 3 := by omega
  have h4 : t ≠ 4 := by omega
  have h5 : t ≠ 5 := by omega
  have h6 : t ≠ 6 := by omega
  simp only [rI, rB, cU, cV, cC, fam, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, or_self, and_self]

set_option maxHeartbeats 8000000 in
theorem kv_nat (m n : ℕ) (hn : 1 ≤ n) (x z : ℕ) (hx : x < 2 * (1 + m + 2 * n) + 3)
    (hz : z < 2 * (1 + m + 2 * n) + 3) :
    ev m n (rI m n x) (rB m n x) (cU z) (cV m n z) (cC m n z) = Kv x z := by
  have T0 := t0 m n
  have T1 := fun b c => t1 m n b c hn
  have T2 := fun b c => t2 m n b c hn
  rcases (by omega : x < 7 ∨ 7 ≤ x) with hx7 | hx7 <;>
    rcases (by omega : z < 7 ∨ 7 ≤ z) with hz7 | hz7
  · interval_cases x <;> interval_cases z <;>
      simp only [ev, rI, rB, cU, cV, cC, Kv, k7] <;> norm_num <;> (try simp only [T0, T1, T2]) <;>
      (try split_ifs) <;> first | (exfalso; omega) | ring1
  · obtain ⟨-, -, hcu, hcv, hcc⟩ := ge7 m n z hz7
    rw [hcu, hcv, hcc]
    unfold fam
    have hK : Kv x z = 0 := by unfold Kv; split_ifs <;> omega
    rw [hK]
    by_cases hf : z < 7 + (m + 2 * n - 1) <;> simp only [hf, ↓reduceIte] <;>
      interval_cases x <;> simp only [ev, rI, rB] <;> norm_num <;> (try simp only [T0, T1, T2]) <;>
      (try split_ifs) <;> first | (exfalso; omega) | ring1
  · obtain ⟨hri, hrb, -, -, -⟩ := ge7 m n x hx7
    rw [hri, hrb]
    unfold fam
    have hK : Kv x z = 0 := by unfold Kv; split_ifs <;> omega
    rw [hK]
    by_cases hf : x < 7 + (m + 2 * n - 1) <;> simp only [hf, ↓reduceIte] <;>
      interval_cases z <;> simp only [ev, cU, cV, cC] <;> norm_num <;> (try simp only [T0, T1, T2]) <;>
      (try split_ifs) <;> first | (exfalso; omega) | ring1
  · obtain ⟨hri, hrb, hcu, hcv, hcc⟩ := ge7 m n x hx7
    obtain ⟨-, -, hcu', hcv', hcc'⟩ := ge7 m n z hz7
    rw [hri, hrb, hcu', hcv', hcc']
    unfold fam Kv
    by_cases hf : x < 7 + (m + 2 * n - 1) <;> by_cases hg : z < 7 + (m + 2 * n - 1) <;>
      simp only [hf, hg, ↓reduceIte, ev] <;> norm_num <;> (try simp only [T0]) <;>
      (try split_ifs) <;> first | (exfalso; omega) | ring1

/-- The rows of the minor. -/
def rows (m n : ℕ) (hn : 1 ≤ n) (t : Fin (2 * (1 + m + 2 * n) + 3)) : Fin 3 × Fin (1 + m + 2 * n) :=
  (⟨rI m n t, by unfold rI; split_ifs <;> omega⟩,
    ⟨rB m n t, by have := t.isLt; unfold rB; split_ifs <;> omega⟩)

/-- The columns of the minor. -/
def cols (m n : ℕ) (hn : 1 ≤ n) (t : Fin (2 * (1 + m + 2 * n) + 3)) :
    (Fin 3 × Fin 3) × Fin (1 + m + 2 * n) :=
  ((⟨cU t, by unfold cU; split_ifs <;> omega⟩, ⟨cV m n t, by unfold cV; split_ifs <;> omega⟩),
    ⟨cC m n t, by have := t.isLt; unfold cC rB; split_ifs <;> omega⟩)

theorem entry (m n : ℕ) (hn : 1 ≤ n) (x z : Fin (2 * (1 + m + 2 * n) + 3)) :
    koszulRestrictedEntry (Tz m n) (Msel m n) (rows m n hn x) (cols m n hn z) = Kv x z := by
  rw [← kv_nat m n hn x z x.isLt z.isLt]
  have hlt : cU z < cV m n z := by unfold cU cV; split_ifs <;> omega
  simp only [koszulRestrictedEntry, msel_sum m n hn, rows, cols, Fin.mk_lt_mk, hlt, ↓reduceIte, ev,
    Fin.ext_iff]

/-- The entries of `2` times the inverse of the `7 × 7` corner. -/
def b7 (z y : ℕ) : ℤ :=
  if z = 0 ∧ y = 0 then 2 else if z = 1 ∧ y = 1 then -2 else if z = 2 ∧ y = 0 then 2
  else if z = 2 ∧ y = 2 then 2 else if z = 3 ∧ y = 1 then 2 else if z = 3 ∧ y = 3 then -2
  else if z = 4 ∧ y = 4 then 1 else if z = 4 ∧ y = 5 then -1 else if z = 4 ∧ y = 6 then 1
  else if z = 5 ∧ y = 4 then -1 else if z = 5 ∧ y = 5 then -1 else if z = 5 ∧ y = 6 then -1
  else if z = 6 ∧ y = 4 then 1 else if z = 6 ∧ y = 5 then 1 else if z = 6 ∧ y = 6 then -1 else 0

/-- `2` times the inverse of the minor. -/
def Bv (z y : ℕ) : ℤ := if z < 7 ∧ y < 7 then b7 z y else if z = y then -2 else 0

theorem corner (x y : ℕ) (hx : x < 7) (hy : y < 7) :
    ∑ z ∈ Finset.range 7, Kv x z * Bv z y = if x = y then 2 else 0 := by
  interval_cases x <;> interval_cases y <;> decide

theorem hB (m n : ℕ) (hn : 1 ≤ n) (x y : Fin (2 * (1 + m + 2 * n) + 3)) :
    ∑ z, koszulRestrictedEntry (Tz m n) (Msel m n) (rows m n hn x) (cols m n hn z) * Bv z y =
      if x = y then 2 else 0 := by
  simp only [entry]
  rw [Fin.sum_univ_eq_sum_range (fun z => Kv x z * Bv z y)]
  have hN : 7 ≤ 2 * (1 + m + 2 * n) + 3 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  have hx := x.isLt
  have hy := y.isLt
  by_cases hx7 : (x : ℕ) < 7
  · by_cases hy7 : (y : ℕ) < 7
    · rw [corner x y hx7 hy7, Finset.sum_eq_zero]
      · simp [Fin.ext_iff]
      · intro z hz
        simp only [Finset.mem_Ico] at hz
        simp only [Kv]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_mul]
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · simp only [Fin.ext_iff]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        simp
      · intro z hz
        simp only [Finset.mem_Ico] at hz
        simp only [Kv]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_mul]
      · intro z hz
        simp only [Finset.mem_range] at hz
        simp only [Bv]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_single (x : ℕ)]
    · simp only [Kv, Bv, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring1
    · intro z _ hz
      simp only [Kv]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hz)), zero_mul]
    · intro h
      simp only [Finset.mem_Ico] at h
      omega
    · intro z hz
      simp only [Finset.mem_range] at hz
      simp only [Kv]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_mul]

theorem lower (m n : ℕ) (hn : 1 ≤ n) :
    m + 2 * n + 3 ≤ borderRank (fun i j o => ((Tz m n i j o : ℤ) : ℂ)) := by
  have h := le_borderRank_of_int_koszul ℂ (Tz m n) (Msel m n) (rows m n hn) (cols m n hn)
    (fun z y => Bv z y) 2 (fun x y => hB m n hn x y) (by norm_num)
  change 2 * (1 + m + 2 * n) + 3 ≤ 2 * _ at h
  omega

theorem main (m n : ℕ) (h_n : 1 ≤ n) :
    (m + 2 * n + 3) ≤ OpenTanuki.bilinearBorderRank (Catalogue.superformJordanSuperalgebraMultiplication m n ℂ) := by
  refine le_of_le_of_eq ?_ (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).symm
  rw [tensor_cast]
  exact lower m n h_n

end JordanSuperalgebrasOfSuperforms.R004464