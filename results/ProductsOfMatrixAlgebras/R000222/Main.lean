import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.MatMulKoszul
import OpenTanuki.Catalogue.SimultaneousProducts
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor

/-! Strassen's bound through a Koszul flattening: the restriction of the first factor of ⟨q, q, 1⟩ to the identity, the cyclic shift, and diag(0, …, q - 1) has an invertible Koszul block of size 3q over every field of characteristic zero, so ⟨q, q, p q⟩ has border rank at least 3 p q²/2; it is a restriction of 141 independent products of q × q matrices, here q = n^4. -/

namespace ProductsOfMatrixAlgebras.R000222
open OpenTanuki OpenTanuki.MatMulKoszul Matrix
open scoped Kronecker

/-- A scaled integer right inverse of a `ρ × ρ` submatrix of the Koszul block of `⟨m, n, 1⟩`
restricted by `e` linear forms gives `ρ p ≤ (e - 1)` times the border rank of `⟨m, n, p⟩` over
every field in which the scale is nonzero. -/
theorem le_borderRank_matMul_of_koszul_block_smul {e m n ρ : ℕ} (F : Type) [Field F]
    (M : Matrix (Fin e) (Fin (m * n)) ℤ) (rs : Fin ρ → Fin e × Fin n)
    (cs : Fin ρ → (Fin e × Fin e) × Fin m) (B : Matrix (Fin ρ) (Fin ρ) ℤ) (d : ℤ)
    (hB : Matrix.of (fun t t' => block M (rs t) (cs t')) * B = d • 1) (hd : (d : F) ≠ 0)
    (p : ℕ) :
    ρ * p ≤ (e - 1) * borderRank (Tensor.matMul (R := F) m n p) := by
  have cert : (NaturalFlattening.koszulFirst.{0}.intMatrix (restricted M p)).submatrix
      (rows rs p) (cols cs p) * (B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℤ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm = d • 1 := by
    rw [minor_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hB, Matrix.one_mul,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hb := NaturalFlattening.koszulFirst.{0}.le_borderRank_of_int_mul_eq_smul_one (F := F)
    (restricted M p) (rows rs p) (cols cs p) _ cert hd
  rw [restricted_eq F M p] at hb
  have hr : borderRank ((Tensor.matMul m n p).mapFirst (M.map (Int.castRingHom F))) ≤
      borderRank (Tensor.matMul (R := F) m n p) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)
  exact hb.trans (Nat.mul_le_mul_left _ hr)

/-- `⟨q, q, pq⟩` is a restriction of `p` independent products of `q × q` matrices: the first
factor is copied into every product, and the `p` column blocks of the second factor and of the
product are the `p` products. -/
theorem matMul_eq_transform (F : Type) [Field F] (p q : ℕ) :
    Tensor.matMul (R := F) q q (p * q) = (Tensor.simMatMul F p q).transform
      (fun x X => if (finProdFinEquiv.symm X).2 = x then 1 else 0)
      (fun y Y => if Y = finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm y).2).1,
        finProdFinEquiv ((finProdFinEquiv.symm y).1,
          (finProdFinEquiv.symm (finProdFinEquiv.symm y).2).2)) then 1 else 0)
      (fun z Z => if Z = finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).2).1,
        finProdFinEquiv ((finProdFinEquiv.symm z).1,
          (finProdFinEquiv.symm (finProdFinEquiv.symm z).2).2)) then 1 else 0) := by
  funext x y z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨s, c0⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨⟨s', c0'⟩, rfl⟩ := finProdFinEquiv.surjective c'
  simp only [Tensor.transform, Tensor.mapFirst, Tensor.mapSecond, Tensor.mapThird,
    Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Tensor.simMatMul, Tensor.matMul_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hs : s = s'
  · subst hs
    simp
  · simp [hs]

theorem borderRank_matMul_le_simMatMul (F : Type) [Field F] (p q : ℕ) :
    borderRank (Tensor.matMul (R := F) q q (p * q)) ≤ borderRank (Tensor.simMatMul F p q) := by
  rw [matMul_eq_transform]
  exact borderRank_transform_le _ _ _ _

/-- The cyclic shift `e_{b+1} ↦ e_b`, with `e_0 ↦ e_{q-1}`. -/
def shiftM (q : ℕ) : Matrix (Fin q) (Fin q) ℤ := fun b a =>
  if (a : ℕ) = b + 1 ∨ ((b : ℕ) + 1 = q ∧ (a : ℕ) = 0) then 1 else 0

/-- The diagonal matrix `diag(0, 1, …, q - 1)`. -/
def diagM (q : ℕ) : Matrix (Fin q) (Fin q) ℤ := Matrix.diagonal fun b => (b : ℤ)

/-- `q - 1` times the inverse of the commutator of the shift and the diagonal matrix. -/
def invM (q : ℕ) : Matrix (Fin q) (Fin q) ℤ := fun a c =>
  if (a : ℕ) = c + 1 then (q : ℤ) - 1 else if ((c : ℕ) + 1 = q ∧ (a : ℕ) = 0) then -1 else 0

theorem comm_mul_invM (q : ℕ) (hq : 2 ≤ q) :
    (shiftM q * diagM q - diagM q * shiftM q) * invM q = ((q : ℤ) - 1) • 1 := by
  ext b c
  rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [diagM, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_sub_distrib]
  have hb := b.isLt
  have hc := c.isLt
  by_cases hbq : (b : ℕ) + 1 < q
  · rw [Finset.sum_eq_single ⟨(b : ℕ) + 1, hbq⟩]
    · simp only [shiftM, invM, true_or, ite_true]
      have h1 : ¬ ((c : ℕ) + 1 = q ∧ (b : ℕ) + 1 = 0) := by omega
      by_cases hbc : b = c
      · subst hbc; simp; ring
      · have hv : ¬ ((b : ℕ) = c) := fun h => hbc (Fin.ext h)
        simp [hv, hbc]
    · intro a _ ha
      have : ¬ ((a : ℕ) = b + 1 ∨ ((b : ℕ) + 1 = q ∧ (a : ℕ) = 0)) := by
        rintro (h | ⟨h, _⟩)
        · exact ha (Fin.ext h)
        · omega
      simp [shiftM, this]
    · simp
  · have hbq' : (b : ℕ) + 1 = q := by omega
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [shiftM, invM, hbq', true_and, or_true, ite_true]
      have h0 : ¬ ((0 : ℕ) = (b : ℕ) + 1) := by omega
      have h0' : ¬ ((0 : ℕ) = (c : ℕ) + 1) := by omega
      simp only [h0', ite_false]
      by_cases hbc : b = c
      · subst hbc; simp [hbq']; push_cast [← hbq']; ring
      · have : ¬ ((c : ℕ) + 1 = q) := fun h => hbc (Fin.ext (by omega))
        simp [this, hbc]
    · intro a _ ha
      have : ¬ ((a : ℕ) = b + 1 ∨ ((b : ℕ) + 1 = q ∧ (a : ℕ) = 0)) := by
        rintro (h | ⟨_, h⟩)
        · omega
        · exact ha (Fin.ext h)
      simp [shiftM, this]
    · simp

/-- The three restricting forms: the identity, the shift, and the diagonal matrix. -/
def Ys (q : ℕ) : Fin 3 → Matrix (Fin q) (Fin q) ℤ := ![1, shiftM q, diagM q]

/-- The restriction of the first mode of `⟨q, q, 1⟩` by the three forms: the entry `(a, b)` of
the `u`-th form is `Ys u b a`. -/
def restrM (q : ℕ) : Matrix (Fin 3) (Fin (q * q)) ℤ := fun u x =>
  Ys q u (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1

/-- The pairs `u < v` of the three forms. -/
def pr : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The Koszul block in `3 × 3` blocks of size `q`. -/
def Kb (q : ℕ) : Fin 3 → Fin 3 → Matrix (Fin q) (Fin q) ℤ :=
  ![![shiftM q, diagM q, 0], ![-1, 0, diagM q], ![0, -1, -shiftM q]]

/-- `q - 1` times the inverse of the Koszul block, in `3 × 3` blocks. -/
def Lb (q : ℕ) : Fin 3 → Fin 3 → Matrix (Fin q) (Fin q) ℤ :=
  let Y1 := shiftM q; let Y2 := diagM q; let S := invM q; let D := ((q : ℤ) - 1) • (1 : Matrix (Fin q) (Fin q) ℤ)
  ![![Y2 * S, Y2 * S * Y1 - D, Y2 * S * Y2], ![-(Y1 * S), -(Y1 * S * Y1), -(Y1 * S * Y2) - D],
    ![S, S * Y1, S * Y2]]

theorem block_eq (q : ℕ) (i : Fin 3) (b : Fin q) (j : Fin 3) (a : Fin q) :
    block (restrM q) (i, b) (pr j, a) = Kb q i j b a := by
  fin_cases i <;> fin_cases j <;> simp [block, restrM, pr, Kb, Ys]

theorem Kb_mul_Lb (q : ℕ) (hq : 2 ≤ q) (i k : Fin 3) :
    ∑ j, Kb q i j * Lb q j k =
      if i = k then ((q : ℤ) - 1) • (1 : Matrix (Fin q) (Fin q) ℤ) else 0 := by
  have hC := comm_mul_invM q hq
  have hD1 : shiftM q * (((q : ℤ) - 1) • (1 : Matrix (Fin q) (Fin q) ℤ)) =
      (((q : ℤ) - 1) • (1 : Matrix (Fin q) (Fin q) ℤ)) * shiftM q := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hD2 : diagM q * (((q : ℤ) - 1) • (1 : Matrix (Fin q) (Fin q) ℤ)) =
      (((q : ℤ) - 1) • (1 : Matrix (Fin q) (Fin q) ℤ)) * diagM q := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  simp only [Fin.sum_univ_three, Kb, Lb]
  generalize ((q : ℤ) - 1) • (1 : Matrix (Fin q) (Fin q) ℤ) = D at *
  generalize shiftM q = Y1 at *
  generalize diagM q = Y2 at *
  generalize invM q = S at *
  fin_cases i <;> fin_cases k
  · calc _ = (Y1 * Y2 - Y2 * Y1) * S := by simp; noncomm_ring
      _ = _ := by rw [hC]; rfl
  · calc _ = ((Y1 * Y2 - Y2 * Y1) * S) * Y1 - Y1 * D := by simp; noncomm_ring
      _ = _ := by rw [hC, hD1]; simp
  · calc _ = ((Y1 * Y2 - Y2 * Y1) * S) * Y2 - Y2 * D := by simp; noncomm_ring
      _ = _ := by rw [hC, hD2]; simp
  all_goals simp
  all_goals noncomm_ring

/-- The selected rows of the Koszul block: all of them, in `3` blocks of size `q`. -/
def rsel (q : ℕ) (t : Fin (3 * q)) : Fin 3 × Fin q := finProdFinEquiv.symm t

/-- The selected columns of the Koszul block: the pairs `u < v` and all `q` indices. -/
def csel (q : ℕ) (t : Fin (3 * q)) : (Fin 3 × Fin 3) × Fin q :=
  (pr (finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)

/-- The scaled inverse of the selected Koszul block. -/
def Bm (q : ℕ) : Matrix (Fin (3 * q)) (Fin (3 * q)) ℤ := fun t t' =>
  Lb q (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t').1 (finProdFinEquiv.symm t).2
    (finProdFinEquiv.symm t').2

theorem block_mul (q : ℕ) (hq : 2 ≤ q) :
    Matrix.of (fun t t' => block (restrM q) (rsel q t) (csel q t')) * Bm q = ((q : ℤ) - 1) • 1 := by
  ext t t''
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨k, c⟩, rfl⟩ := finProdFinEquiv.surjective t''
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, rsel, csel, Bm, Equiv.symm_apply_apply, block_eq]
  have h := congrFun (congrFun (Kb_mul_Lb q hq i k) b) c
  rw [Matrix.sum_apply] at h
  simp only [Matrix.mul_apply] at h
  rw [h, Matrix.smul_apply, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hik : i = k
  · subst hik; by_cases hbc : b = c <;> simp [hbc]
  · simp [hik]

/-- Strassen's bound: over every field of characteristic zero, `⟨q, q, p⟩` with `q ≥ 2` has
border rank at least `3 q p / 2`. -/
theorem three_mul_le_borderRank (F : Type) [Field F] [CharZero F] (q p : ℕ) (hq : 2 ≤ q) :
    3 * q * p ≤ 2 * borderRank (Tensor.matMul (R := F) q q p) := by
  have hd : (((q : ℤ) - 1 : ℤ) : F) ≠ 0 := by
    have : ((q : ℤ) - 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  exact le_borderRank_matMul_of_koszul_block_smul F (restrM q) (rsel q) (csel q) (Bm q) _
    (block_mul q hq) hd p

theorem le_borderRank_simMatMul (F : Type) [Field F] [CharZero F] (p q : ℕ) (hq : 2 ≤ q) :
    3 * q * (p * q) ≤ 2 * borderRank (Tensor.simMatMul F p q) :=
  (three_mul_le_borderRank F q (p * q) hq).trans
    (Nat.mul_le_mul_left 2 (borderRank_matMul_le_simMatMul F p q))

theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have h' : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast h'

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    ((⌈(((423 : ℚ) * ((n : ℚ) ^ 8)) / (2 : ℚ))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 141 n 4) : ℕ) : ℚ) := by
  unfold Catalogue.simultaneousMatrixMultiplicationPowerSide Catalogue.simultaneousMatrixMultiplication
  rw [Phase1.bilinearBorderRank_tensorBilin]
  apply ceil_le_natCast
  have hq : 2 ≤ n ^ 4 := le_trans h_n (Nat.le_self_pow (by norm_num) n)
  have h := le_borderRank_simMatMul ℂ 141 (n ^ 4) hq
  have h' : ((3 * n ^ 4 * (141 * n ^ 4) : ℕ) : ℚ) ≤
      ((2 * borderRank (Tensor.simMatMul ℂ 141 (n ^ 4)) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  have e : ((n : ℚ) ^ 4) * ((n : ℚ) ^ 4) = (n : ℚ) ^ 8 := by ring
  nlinarith

end ProductsOfMatrixAlgebras.R000222