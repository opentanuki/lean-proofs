import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Koszul bounds for `⟨m, n, p⟩` that hold for every `p`. Restrict the first mode of
`⟨m, n, p⟩` by an integer matrix `M` with `e` rows. The Koszul flattening of the restriction
does not mix the `p` columns of the second factor, so a `ρ × ρ` submatrix of the block of one
column gives a `ρ p × ρ p` submatrix that is the Kronecker product of that block with the identity
of size `p`. An integer right inverse of the block then gives `ρ p ≤ (e - 1)` times the border
rank over every field. With three linear forms this gives border rank at least `3 p` for
`⟨2, 2, p⟩`, `4 p` for `⟨3, 3, p⟩`, and `6 p` for `⟨4, 4, p⟩`. -/

namespace OpenTanuki

open Matrix
open scoped Kronecker

namespace MatMulKoszul

variable {e m n ρ : ℕ}

/-- The integer tensor `⟨m, n, p⟩` with its first mode restricted by the rows of `M`. -/
def restricted (M : Matrix (Fin e) (Fin (m * n)) ℤ) (p : ℕ) : Tensor e (n * p) (m * p) ℤ :=
  fun i y z => if (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm z).2 then
    M i (finProdFinEquiv ((finProdFinEquiv.symm z).1, (finProdFinEquiv.symm y).1)) else 0

theorem restricted_eq (F : Type) [Field F] (M : Matrix (Fin e) (Fin (m * n)) ℤ) (p : ℕ) :
    (fun i j o => (restricted M p i j o : F)) =
      (Tensor.matMul m n p).mapFirst (M.map (Int.castRingHom F)) := by
  funext i y z
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a, c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [Tensor.matMul_mapFirst_apply]
  by_cases hc : c = c' <;> simp [restricted, hc]

/-- An entry of the Koszul flattening of the restriction of `⟨m, n, 1⟩` by `M`. -/
def block (M : Matrix (Fin e) (Fin (m * n)) ℤ) (ib : Fin e × Fin n)
    (uva : (Fin e × Fin e) × Fin m) : ℤ :=
  if uva.1.1 < uva.1.2 then
    (if ib.1 = uva.1.1 then M uva.1.2 (finProdFinEquiv (uva.2, ib.2)) else 0) -
      (if ib.1 = uva.1.2 then M uva.1.1 (finProdFinEquiv (uva.2, ib.2)) else 0)
  else 0

/-- The rows of the Koszul flattening selected by `rs` in each column block. -/
def rows (rs : Fin ρ → Fin e × Fin n) (p : ℕ) (x : Fin (ρ * p)) : Fin e × Fin (n * p) :=
  ((rs (finProdFinEquiv.symm x).1).1,
    finProdFinEquiv ((rs (finProdFinEquiv.symm x).1).2, (finProdFinEquiv.symm x).2))

/-- The columns of the Koszul flattening selected by `cs` in each column block. -/
def cols (cs : Fin ρ → (Fin e × Fin e) × Fin m) (p : ℕ) (y : Fin (ρ * p)) :
    (Fin e × Fin e) × Fin (m * p) :=
  ((cs (finProdFinEquiv.symm y).1).1,
    finProdFinEquiv ((cs (finProdFinEquiv.symm y).1).2, (finProdFinEquiv.symm y).2))

theorem minor_eq (M : Matrix (Fin e) (Fin (m * n)) ℤ) (rs : Fin ρ → Fin e × Fin n)
    (cs : Fin ρ → (Fin e × Fin e) × Fin m) (p : ℕ) :
    (NaturalFlattening.koszulFirst.{0}.intMatrix (restricted M p)).submatrix (rows rs p)
      (cols cs p) =
      (Matrix.of (fun t t' => block M (rs t) (cs t')) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℤ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [NaturalFlattening.intMatrix_eq]
  funext x y
  obtain ⟨⟨t, c⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨t', c'⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [Matrix.submatrix_apply, rows, cols, Equiv.symm_apply_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.of_apply]
  change Tensor.koszulFirst (restricted M p) _ _ = _
  by_cases hc : c = c'
  · subst hc
    simp [Tensor.koszulFirst, restricted, block]
  · simp [Tensor.koszulFirst, restricted, hc]

end MatMulKoszul

open MatMulKoszul

/-- An integer right inverse of a `ρ × ρ` submatrix of the Koszul block of `⟨m, n, 1⟩` restricted
by `e` linear forms gives `ρ p ≤ (e - 1)` times the border rank of `⟨m, n, p⟩` over every
field. -/
theorem Tensor.le_borderRank_matMul_of_koszul_block (F : Type) [Field F]
    (M : Matrix (Fin e) (Fin (m * n)) ℤ) (rs : Fin ρ → Fin e × Fin n)
    (cs : Fin ρ → (Fin e × Fin e) × Fin m) (B : Matrix (Fin ρ) (Fin ρ) ℤ)
    (hB : Matrix.of (fun t t' => block M (rs t) (cs t')) * B = 1) (p : ℕ) :
    ρ * p ≤ (e - 1) * borderRank (Tensor.matMul (R := F) m n p) := by
  have cert : (NaturalFlattening.koszulFirst.{0}.intMatrix (restricted M p)).submatrix
      (rows rs p) (cols cs p) * (B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℤ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm = (1 : ℤ) • 1 := by
    rw [minor_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hB, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, one_smul]
  have hb := NaturalFlattening.koszulFirst.{0}.le_borderRank_of_int_mul_eq_smul_one (F := F)
    (restricted M p) (rows rs p) (cols cs p) _ cert (by simp)
  rw [restricted_eq F M p] at hb
  have hr : borderRank ((Tensor.matMul m n p).mapFirst (M.map (Int.castRingHom F))) ≤
      borderRank (Tensor.matMul (R := F) m n p) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)
  exact hb.trans (Nat.mul_le_mul_left _ hr)

private theorem block_two_mul :
    Matrix.of (fun t t' => block (m := 2) (n := 2) !![0, 0, 0, 1; 0, 1, 1, 0; 1, 0, 0, 0]
      (![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] t)
      (![((0, 1), 0), ((0, 1), 1), ((0, 2), 0), ((0, 2), 1), ((1, 2), 0), ((1, 2), 1)] t')) *
    !![0, 1, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; 1, 0, 0, 1, 0, 0; 0, 0, -1, 0, 0, -1;
      0, 0, 1, 0, 0, 0; 0, 0, 0, 0, -1, 0] = 1 := by
  decide +kernel

/-- Over every field, the multiplication of a `2 × 2` matrix by a `2 × p` matrix has border
rank at least `3 p`. -/
theorem Tensor.three_mul_le_borderRank_matMul_two_two (F : Type) [Field F] (p : ℕ) :
    3 * p ≤ borderRank (Tensor.matMul (R := F) 2 2 p) := by
  have h := Tensor.le_borderRank_matMul_of_koszul_block F _ _ _ _ block_two_mul p
  change 6 * p ≤ 2 * _ at h
  omega

private theorem block_three_mul :
    Matrix.of (fun t t' => block (m := 3) (n := 3)
      !![0, 0, 1, 0, -1, -1, -1, -1, 0; 0, -1, 0, -1, -1, 0, -1, 1, 0;
        0, 1, 0, 0, 0, 0, -1, 0, -1]
      (![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)] t)
      (![((0, 1), 0), ((0, 1), 2), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((1, 2), 0),
        ((1, 2), 1), ((1, 2), 2)] t')) *
    !![1, 0, -1, 1, 0, -1, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0; 2, 1, -2, 1, 0, -1, 0, 0;
      -3, 0, 3, -2, -1, 0, -1, 1; 0, 0, -1, 0, 0, 0, 0, 0; 1, 0, -1, 0, 1, 0, 0, 0;
      1, 0, 0, 1, 0, 0, 1, 0; -1, 0, 1, -1, 0, 0, 0, 0] = 1 := by
  decide +kernel

/-- Over every field, the multiplication of a `3 × 3` matrix by a `3 × p` matrix has border
rank at least `4 p`. -/
theorem Tensor.four_mul_le_borderRank_matMul_three_three (F : Type) [Field F] (p : ℕ) :
    4 * p ≤ borderRank (Tensor.matMul (R := F) 3 3 p) := by
  have h := Tensor.le_borderRank_matMul_of_koszul_block F _ _ _ _ block_three_mul p
  change 8 * p ≤ 2 * _ at h
  omega

private theorem block_four_mul :
    Matrix.of (fun t t' => block (m := 4) (n := 4)
      !![0, 0, -1, 0, 0, -1, 0, -1, 0, 1, -1, 0, 0, 0, 0, -1;
        1, -1, -1, 0, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 1, 1;
        0, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, 1, 0, 0, 1, 0]
      (![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
        (2, 2), (2, 3)] t)
      (![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 2), 0), ((0, 2), 1),
        ((0, 2), 2), ((0, 2), 3), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2), ((1, 2), 3)] t')) *
    !![1, 0, 0, -1, -1, 1, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0;
      -1, -1, 0, 1, 0, -2, 0, 0, 0, 0, 0, 0; 1, 1, 0, -1, -1, 1, 0, 1, 0, 0, 0, 0;
      2, -1, 1, -5, -5, 2, -2, 5, -1, -2, 1, -1; 1, 3, -1, -1, 0, 3, 1, -1, 0, 0, 0, 1;
      0, 2, -1, 1, 1, 1, 1, -2, 0, 0, 0, 1; -1, -2, 1, 1, 0, -2, 0, 0, 0, 0, 0, 0;
      -1, 0, 0, 2, 2, -1, 1, -2, 0, 1, 0, 0; -1, 0, 0, 2, 2, -1, 1, -2, 1, 1, 0, 0;
      -1, 0, 0, 2, 3, -1, 1, -2, 1, 1, 0, 0; 0, 1, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0] = 1 := by
  decide +kernel

/-- Over every field, the multiplication of a `4 × 4` matrix by a `4 × p` matrix has border
rank at least `6 p`. -/
theorem Tensor.six_mul_le_borderRank_matMul_four_four (F : Type) [Field F] (p : ℕ) :
    6 * p ≤ borderRank (Tensor.matMul (R := F) 4 4 p) := by
  have h := Tensor.le_borderRank_matMul_of_koszul_block F _ _ _ _ block_four_mul p
  change 12 * p ≤ 2 * _ at h
  omega

end OpenTanuki
