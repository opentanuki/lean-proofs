import Catalogue.JordanSpinFactors
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Standard.CoppersmithWinograd
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Catalogue.KoszulCertificate

/-! Multiplication in the Jordan spin factor `J(ℝ^m)`, `m ≥ 2`, has border rank `m + 2`. In the basis
`1, e_1, …, e_m` its structure tensor is the little Coppersmith-Winograd tensor plus `1 ⊗ 1 ⊗ 1`. The
order-three approximation of Coppersmith and Winograd (1990) with `m + 2` terms, with the coefficient
`1 - m t` of the last term changed to `1 - m t + t^3`, approximates the spin factor, which gives the upper
bound. For the lower bound, restrict the first mode to the coordinates of `1, e_1, e_2`: the Koszul
flattening of degree `1` has a `(2m + 3) × (2m + 3)` submatrix, triangular with diagonal entries `±1`,
which gives `2m + 3 ≤ 2 r` for the border rank `r`. -/

namespace JordanSpinFactors.R004541
open OpenTanuki Finset Polynomial

section CW

variable {R : Type*} [CommRing R]

/-- The vector `1 + t e_v`. -/
noncomputable def sPert {q : ℕ} (v : Fin q) : Vec (q + 1) R[X] :=
  Fin.cases 1 (fun i => if i = v then X else 0)

/-- The vector `1 + t^2 ∑_i e_i`. -/
noncomputable def sCommon (q : ℕ) : Vec (q + 1) R[X] := Fin.cases 1 (fun _ => X ^ 2)

/-- The vector `e_0`. -/
noncomputable def sOrigin (q : ℕ) : Vec (q + 1) R[X] := Fin.cases 1 (fun _ => 0)

/-- The Coppersmith-Winograd family over `R[t]`. -/
noncomputable def sFam {q : ℕ} : Tensor (q + 1) (q + 1) (q + 1) R[X] :=
  fun i j k =>
    if i = 0 then
      if j = 0 ∨ k = 0 then 0 else C (if j = k then 1 else 0) - X
    else if j = 0 then
      if k = 0 then 0 else C (if i = k then 1 else 0) - X
    else if k = 0 then C (if i = j then 1 else 0) - X
    else C (if i = j ∧ j = k then 1 else 0) * X - X ^ 3

theorem sPert_sum {q : ℕ} (i : Fin q) (u : Fin q → R[X]) :
    (∑ v, sPert v i.succ * u v) = X * u i := by
  rw [sum_eq_single i]
  · simp [sPert]
  · intro j _ hij
    simp [sPert, Ne.symm hij]
  · exact fun h => (h (mem_univ i)).elim

theorem sFam_coeff_zero (q : ℕ) :
    (sFam (R := R) (q := q)).polynomialCoeff 0 = Tensor.coppersmithWinograd q := by
  funext i j k
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp (config := { contextual := true }) [sFam, Tensor.polynomialCoeff, Tensor.coppersmithWinograd,
      Polynomial.coeff_zero_eq_eval_zero, apply_ite]

theorem sFam_identity {q : ℕ} (i j k : Fin (q + 1)) :
    X ^ 3 * sFam (R := R) i j k =
      (∑ v : Fin q, X * sPert v i * sPert v j * sPert v k) -
        sCommon q i * sCommon q j * sCommon q k +
        (1 - (q : R[X]) * X) * sOrigin q i * sOrigin q j * sOrigin q k := by
  simp only [mul_assoc]
  rw [← mul_sum]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => simp [sFam, sPert, sCommon, sOrigin]; ring
      | succ k => simp [sFam, sPert, sCommon, sOrigin, eq_comm, pow_two]
    | succ j =>
      simp only [show ∀ v : Fin q, sPert (R := R) v 0 = 1 by intro v; rfl, one_mul]
      rw [sPert_sum]
      cases k using Fin.cases with
      | zero => simp [sFam, sPert, sCommon, sOrigin, pow_two]
      | succ k =>
        by_cases hjk : j = k
        · subst k
          simp [sFam, sPert, sCommon, sOrigin]
          ring
        · simp [sFam, sPert, sCommon, sOrigin, hjk, Ne.symm hjk]
          ring
  | succ i =>
    rw [sPert_sum]
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => simp [sFam, sPert, sCommon, sOrigin, pow_two]
      | succ k =>
        by_cases hik : i = k
        · subst k
          simp [sFam, sPert, sCommon, sOrigin]
          ring
        · simp [sFam, sPert, sCommon, sOrigin, hik, Ne.symm hik]
          ring
    | succ j =>
      by_cases hij : i = j
      · subst j
        cases k using Fin.cases with
        | zero => simp [sFam, sPert, sCommon, sOrigin]; ring
        | succ k =>
          by_cases hik : i = k
          · subst k
            simp [sFam, sPert, sCommon, sOrigin]
            ring
          · simp [sFam, sPert, sCommon, sOrigin, hik, Ne.symm hik]
            ring
      · cases k using Fin.cases <;>
          simp [sFam, sPert, sCommon, sOrigin, hij, Ne.symm hij] <;> ring


/-- The family of the spin factor: the Coppersmith-Winograd family plus `e_0 ⊗ e_0 ⊗ e_0`. -/
noncomputable def spinFam {q : ℕ} : Tensor (q + 1) (q + 1) (q + 1) R[X] := fun i j k =>
  sFam (R := R) i j k + if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0

theorem spinFam_identity {q : ℕ} (i j k : Fin (q + 1)) :
    X ^ 3 * spinFam (R := R) i j k =
      (∑ v : Fin q, X * sPert v i * sPert v j * sPert v k) -
        sCommon q i * sCommon q j * sCommon q k +
        (1 - (q : R[X]) * X + X ^ 3) * sOrigin q i * sOrigin q j * sOrigin q k := by
  have h := sFam_identity (R := R) i j k
  have ho : sOrigin (R := R) q i * sOrigin q j * sOrigin q k = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;> simp [sOrigin]
  simp only [spinFam, mul_add, h]
  rw [show (1 - (q : R[X]) * X + X ^ 3) * sOrigin q i * sOrigin q j * sOrigin q k =
      (1 - (q : R[X]) * X) * sOrigin q i * sOrigin q j * sOrigin q k +
        X ^ 3 * (sOrigin q i * sOrigin q j * sOrigin q k) by ring, ho]
  ring

theorem spinFam_coeff_zero (q : ℕ) :
    (spinFam (R := R) (q := q)).polynomialCoeff 0 = Tensor.spinFactor R q := by
  funext i j k
  have h := congrFun (congrFun (congrFun (sFam_coeff_zero (R := R) q) i) j) k
  simp only [Tensor.polynomialCoeff] at h ⊢
  simp only [spinFam, coeff_add, h]
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp [Tensor.coppersmithWinograd, Tensor.spinFactor, Fin.ext_iff]

end CW

theorem spin_hpd (F : Type*) [Field F] (q : ℕ) :
    HasPolynomialDegeneration (Tensor.spinFactor F q) (q + 2) := by
  refine HasPolynomialApproximation.hasPolynomialDegeneration (h := 3) ?_
  refine ⟨spinFam, spinFam_coeff_zero q, ⟨?_⟩⟩
  let a : Fin (q + 2) → Vec (q + 1) F[X] :=
    Fin.snoc (Fin.snoc (fun v : Fin q => (X : F[X]) • sPert (R := F) v)
      (-sCommon q)) ((1 - (q : F[X]) * X + X ^ 3) • sOrigin q)
  let b : Fin (q + 2) → Vec (q + 1) F[X] :=
    Fin.snoc (Fin.snoc sPert (sCommon q)) (sOrigin q)
  refine ⟨a, b, b, fun i j k => ?_⟩
  simp only [a, b, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply,
    smul_eq_mul, Pi.neg_apply, neg_mul]
  rw [← sub_eq_add_neg]
  exact spinFam_identity i j k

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

theorem te_spin (m : ℕ) : (fun i j o => ((Te m 1 i j o : ℤ) : ℝ)) = Tensor.spinFactor ℝ m := by
  funext i j o
  rw [Tensor.spinFactor_eq_cast]
  congr 1
  simp only [Te, tv, Tensor.spinFactor, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | rfl

theorem main (m : ℕ) (h_m : 2 ≤ m) :
    OpenTanuki.bilinearBorderRank (Catalogue.jordanSpinFactorProduct m ℝ) = (m + 2) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  apply le_antisymm
  · exact (spin_hpd ℝ m).borderRank_le
  · have h := lowerK m h_m 1 ℝ
    rw [te_spin] at h
    omega

end JordanSpinFactors.R004541