import Catalogue.Maps.LittleCoppersmithWinogradTensors
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Standard.CoppersmithWinograd
import OpenTanuki.Tensor.Power
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Basic.Complex.Basic

/-! The little Coppersmith-Winograd tensor on `ℂ^{q+1}`, `q ≥ 2`, has border rank `q + 2`. The upper
bound is the order-three approximation of Coppersmith and Winograd (1990) with `q + 2` terms. For the
lower bound, restrict the first mode to the coordinates `0, 1, 2`: the Koszul flattening of degree `1`
has a `(2q + 3) × (2q + 3)` submatrix with diagonal entries `±1` and zeros elsewhere, which gives
`2q + 3 ≤ 2 r` for the border rank `r`. -/

namespace LittleCoppersmithWinogradTensors.R003678
open OpenTanuki Catalogue

theorem hpd_pow (q : ℕ) : ∀ N : ℕ, HasPolynomialDegeneration
    ((Tensor.coppersmithWinograd q : Tensor (q + 1) (q + 1) (q + 1) ℂ).kronPow N) ((q + 2) ^ N)
  | 0 => by
    rw [Tensor.kronPow_zero]
    exact HasPolynomialDegeneration.of_decomposition (Decomposition.unit 1)
  | N + 1 => by
    rw [Tensor.kronPow_succ]
    exact (hpd_pow q N).kron (coppersmithWinograd_hasPolynomialDegeneration ℂ q)

/-- The entries of the little Coppersmith-Winograd tensor plus `ε e_0 ⊗ e_0 ⊗ e_0`. -/
def tv (ε : ℤ) (i j k : ℕ) : ℤ :=
  (if (i = 0 ∧ j = k ∧ j ≠ 0) ∨ (j = 0 ∧ i = k ∧ i ≠ 0) ∨ (k = 0 ∧ i = j ∧ i ≠ 0) then 1 else 0) +
  (if i = 0 ∧ j = 0 ∧ k = 0 then ε else 0)

/-- The little Coppersmith-Winograd tensor plus `ε e_0 ⊗ e_0 ⊗ e_0`, over `ℤ`. -/
def Te (m : ℕ) (ε : ℤ) : Tensor (m + 1) (m + 1) (m + 1) ℤ := fun i j k => tv ε i j k

/-- The restriction of the first mode to the coordinates `0, 1, 2`. -/
def Msel (m : ℕ) : Fin 3 → Fin (m + 1) → ℤ := fun v x => if (x : ℕ) = v then 1 else 0

theorem msel_sum (m : ℕ) (hm : 2 ≤ m) (ε : ℤ) (v : Fin 3) (j o : Fin (m + 1)) :
    ∑ x, Msel m v x * Te m ε x j o = Te m ε ⟨v, by omega⟩ j o := by
  rw [Finset.sum_eq_single ⟨v, by omega⟩]
  · simp [Msel]
  · intro b _ hb
    simp only [Msel]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h; exact hb (Fin.ext h))), zero_mul]
  · simp

/-- The first coordinate of the row of the `t`-th entry of the minor. -/
def rI (m t : ℕ) : ℕ := if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 2 else if t ≤ m + 2 then 1 else 2
/-- The second coordinate of the row of the `t`-th entry of the minor. -/
def rJ (m t : ℕ) : ℕ := if t = 0 then 1 else if t = 1 then 0 else if t = 2 then 0 else if t ≤ m + 2 then t - 2
  else t - m - 2
/-- The first index of the column of the `t`-th entry of the minor. -/
def cU (t : ℕ) : ℕ := if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 1 else 0
/-- The second index of the column of the `t`-th entry of the minor. -/
def cV (m t : ℕ) : ℕ := if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 2 else if t ≤ m + 2 then 1 else 2
/-- The output index of the column of the `t`-th entry of the minor. -/
def cO (m t : ℕ) : ℕ := if t = 0 then 0 else if t = 1 then 2 else if t = 2 then 1 else if t ≤ m + 2 then t - 2
  else t - m - 2

/-- The rows of the minor. -/
def rows (m : ℕ) (hm : 2 ≤ m) (t : Fin (2 * m + 3)) : Fin 3 × Fin (m + 1) :=
  (⟨rI m t, by have := t.isLt; unfold rI; split_ifs <;> omega⟩,
    ⟨rJ m t, by have := t.isLt; unfold rJ; split_ifs <;> omega⟩)

/-- The columns of the minor. -/
def cols (m : ℕ) (hm : 2 ≤ m) (t : Fin (2 * m + 3)) : (Fin 3 × Fin 3) × Fin (m + 1) :=
  ((⟨cU t, by unfold cU; split_ifs <;> omega⟩, ⟨cV m t, by unfold cV; split_ifs <;> omega⟩),
    ⟨cO m t, by have := t.isLt; unfold cO; split_ifs <;> omega⟩)

/-- The entries of the minor. -/
def Kv (ε : ℤ) (x z : ℕ) : ℤ :=
  if x = 0 then (if z = 0 then 1 else 0)
  else if x = 1 then (if z = 0 then -ε else 0) + (if z = 1 then 1 else 0)
  else if z = x then -1 else 0

/-- An entry of the Koszul flattening of the restriction, in coordinates. -/
def ev (ε : ℤ) (i j u v o : ℕ) : ℤ :=
  (if i = u then tv ε v j o else 0) - (if i = v then tv ε u j o else 0)

set_option maxHeartbeats 4000000 in
theorem kv_nat (m : ℕ) (_hm : 2 ≤ m) (ε : ℤ) (x z : ℕ) (hx : x < 2 * m + 3) (hz : z < 2 * m + 3) :
    ev ε (rI m x) (rJ m x) (cU z) (cV m z) (cO m z) = Kv ε x z := by
  unfold ev tv rI rJ cU cV cO Kv
  split_ifs <;> (try simp only [false_and, and_false, false_or, or_false, not_false_eq_true,
    true_and, and_true, not_true_eq_false] at *) <;>
    first | (exfalso; omega) | ring1

theorem entry (m : ℕ) (hm : 2 ≤ m) (ε : ℤ) (x z : Fin (2 * m + 3)) :
    koszulRestrictedEntry (Te m ε) (Msel m) (rows m hm x) (cols m hm z) = Kv ε x z := by
  rw [← kv_nat m hm ε x z x.isLt z.isLt]
  have hlt : cU z < cV m z := by unfold cU cV; split_ifs <;> omega
  simp only [koszulRestrictedEntry, msel_sum m hm, rows, cols, Fin.mk_lt_mk, hlt, ↓reduceIte, ev,
    Fin.ext_iff]
  rfl

/-- The inverse of the minor. -/
def Bv (ε : ℤ) (z y : ℕ) : ℤ :=
  if z = y then (if z ≤ 1 then 1 else -1) else if z = 1 ∧ y = 0 then ε else 0

theorem hB (m : ℕ) (hm : 2 ≤ m) (ε : ℤ) (x y : Fin (2 * m + 3)) :
    ∑ z, koszulRestrictedEntry (Te m ε) (Msel m) (rows m hm x) (cols m hm z) * Bv ε z y =
      if x = y then 1 else 0 := by
  simp only [entry]
  have hx := x.isLt
  by_cases hy : (y : ℕ) = 0
  · rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin (2 * m + 3)) ⟨1, by omega⟩ (by simp)]
    · simp only [Kv, Bv, hy, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring1 | simp_all
    · intro z hz
      simp only [Fin.ext_iff, ne_eq] at hz
      simp only [Bv, hy]
      split_ifs <;> first | (exfalso; omega) | ring1
  · rw [Finset.sum_eq_single y]
    · simp only [Kv, Bv, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring1
    · intro z _ hz
      have hz' : (z : ℕ) ≠ y := fun h => hz (Fin.ext h)
      simp only [Bv, hz', ↓reduceIte]
      split_ifs <;> first | (exfalso; omega) | ring1
    · simp

/-- The Koszul bound: `2m + 3 ≤ 2 r` for the border rank `r`. -/
theorem lowerK (m : ℕ) (hm : 2 ≤ m) (ε : ℤ) (F : Type) [Field F] :
    2 * m + 3 ≤ 2 * borderRank (fun i j o => ((Te m ε i j o : ℤ) : F)) :=
  le_borderRank_of_int_koszul F (Te m ε) (Msel m) (rows m hm) (cols m hm) (fun z y => Bv ε z y) 1
    (fun x y => hB m hm ε x y) (by norm_num)

theorem borderRank_cast3 {m m' : ℕ} (h : m = m') (T : Tensor m m m ℂ) :
    borderRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' ℂ) = borderRank T := by
  subst h
  rfl

theorem kron1 (q : ℕ) :
    (fun a b c => ((Tensor.coppersmithWinograd q : Tensor (q + 1) (q + 1) (q + 1) ℂ).kronPow 1)
      (Fin.cast (pow_one (q + 1)).symm a) (Fin.cast (pow_one (q + 1)).symm b)
      (Fin.cast (pow_one (q + 1)).symm c)) = Tensor.coppersmithWinograd q := by
  funext a b c
  have e : ∀ x : Fin (q + 1), (Fin.cast (pow_one (q + 1)).symm x : Fin ((q + 1) ^ 0 * (q + 1))) =
      finProdFinEquiv ((⟨0, by simp⟩ : Fin ((q + 1) ^ 0)), x) := fun x => Fin.ext (by
        show (x : ℕ) = (finProdFinEquiv ((⟨0, by simp⟩ : Fin ((q + 1) ^ 0)), x) : ℕ)
        rw [finProdFinEquiv_apply_val]
        simp)
  have hu : ∀ x : Fin ((q + 1) ^ 0),
      ((Tensor.coppersmithWinograd q : Tensor (q + 1) (q + 1) (q + 1) ℂ).kronPow 0) x x x = 1 := by
    intro x
    rw [Tensor.kronPow_zero]
    simp only [Tensor.unit]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)
  show ((Tensor.coppersmithWinograd q : Tensor (q + 1) (q + 1) (q + 1) ℂ).kronPow 0).kron
    (Tensor.coppersmithWinograd q) (Fin.cast (pow_one (q + 1)).symm a) (Fin.cast (pow_one (q + 1)).symm b)
      (Fin.cast (pow_one (q + 1)).symm c) = _
  rw [e a, e b, e c, Tensor.kron_apply, hu, one_mul]

theorem te_cw (q : ℕ) : (fun i j o => ((Te q 0 i j o : ℤ) : ℂ)) = Tensor.coppersmithWinograd q := by
  funext i j o
  simp only [Te, tv, Tensor.coppersmithWinograd, ne_eq, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | (exfalso; omega) | simp

theorem main (q : ℕ) (h_q : 2 ≤ q) :
    OpenTanuki.bilinearBorderRank (Catalogue.littleCoppersmithWinogradTensors q 1 ℂ) = (q + 2) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_tensorBilin _).trans ?_
  apply le_antisymm
  · exact (hpd_pow q 1).borderRank_le.trans (le_of_eq (pow_one _))
  · have h := lowerK q h_q 0 ℂ
    rw [te_cw, ← kron1 q, borderRank_cast3 (pow_one (q + 1))] at h
    omega

end LittleCoppersmithWinogradTensors.R003678