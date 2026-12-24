import Catalogue.GeneralLinearLieSuperalgebras
import Catalogue.Properties.Support.Lie

/-! Basic properties of the general linear Lie superalgebras `𝔤𝔩(m|n)`, the record O000218, for
`m, n ≥ 1`, in the basis of matrix units `E_ij`, whose product is the supercommutator
`[X, Y] = XY - (-1)^{|X||Y|} YX`. With the even unit `E_11` and the odd units `E_{1,m+1}` and
`E_{m+1,1}` (indices from `1`):

* `[E_11, E_{1,m+1}] = E_{1,m+1}` and `[E_{1,m+1}, E_11] = -E_{1,m+1}` (`lie_unit_odd`,
  `lie_odd_unit`), so the product is not nilpotent (`not_isNilpotentAlgebra`) and, over every field
  in which `2 ≠ 0`, not commutative (`not_isCommutative`);
* `[E_{1,m+1}, E_{m+1,1}] = [E_{m+1,1}, E_{1,m+1}] = E_11 + E_{m+1,m+1}` (`lie_odd_odd`,
  `lie_odd_odd'`), so over every field in which `2 ≠ 0` the product is not anticommutative
  (`not_isAnticommutative`): odd elements can have nonzero squares. -/

namespace Catalogue

open OpenTanuki Properties

namespace GeneralLinearLieSuperalgebras

variable {m n : ℕ} {F : Type*} [Field F]

/-- The index `i (m + n) + j` of the matrix unit `E_ij` (indices from `0`). -/
def idx (m n : ℕ) (i j : Fin (m + n)) : Fin ((m + n) ^ 2) :=
  ⟨i * (m + n) + j, by
    have hi := i.2
    have hj := j.2
    calc (i : ℕ) * (m + n) + j < (i + 1) * (m + n) := by nlinarith
      _ ≤ (m + n) * (m + n) := Nat.mul_le_mul_right _ hi
      _ = (m + n) ^ 2 := (sq _).symm⟩

/-- The row of the matrix unit at `idx i j` is `i`. -/
theorem row_idx (i j : Fin (m + n)) : row (idx m n i j) = i := by
  have hk : 0 < m + n := Fin.pos i
  ext
  simp only [row, idx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, zero_add]

/-- The column of the matrix unit at `idx i j` is `j`. -/
theorem col_idx (i j : Fin (m + n)) : col (idx m n i j) = j := by
  ext
  simp only [col, idx]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Every index is `idx` of its row and column. -/
theorem idx_row_col (a : Fin ((m + n) ^ 2)) : idx m n (row a) (col a) = a := by
  ext
  simp only [idx, row, col]
  exact Nat.div_add_mod' (a : ℕ) (m + n)

/-- The coordinates of the bracket of two matrix units. -/
private theorem lie_idx_apply (i j p q : Fin (m + n)) (c : Fin ((m + n) ^ 2)) :
    (basis m n F (idx m n i j) * basis m n F (idx m n p q) : GeneralLinearLieSuperalgebras m n F) c
      = (Matrix.single i j (1 : F) * Matrix.single p q 1 -
        (-1) ^ (((parity m i + parity m j) % 2) * ((parity m p + parity m q) % 2)) •
          (Matrix.single p q 1 * Matrix.single i j 1) : Matrix (Fin (m + n)) (Fin (m + n)) F)
        (row c) (col c) := by
  rw [basis, StructAlg.basis_mul_basis_apply]
  simp only [tensor, unit, unitParity, row_idx, col_idx]

/-- The coordinate at `c` of the basis element `E_ij` is `1` exactly when `c` is its index. -/
private theorem basis_idx_apply (i j : Fin (m + n)) (c : Fin ((m + n) ^ 2)) :
    basis m n F (idx m n i j) c = Matrix.single i j (1 : F) (row c) (col c) := by
  rw [basis, StructAlg.basis_apply, Matrix.single_apply]
  by_cases h : idx m n i j = c
  · subst h; simp [row_idx, col_idx]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hi, hj⟩
    apply h
    rw [hi, hj, idx_row_col]

/-- The first index `0`, of parity `0` when `m ≥ 1`. -/
def z (hm : 1 ≤ m) : Fin (m + n) := ⟨0, by omega⟩

/-- The index `m`, the first of parity `1` when `n ≥ 1`. -/
def o (hn : 1 ≤ n) : Fin (m + n) := ⟨m, by omega⟩

/-- The first index has parity `0`. -/
private theorem parity_z (hm : 1 ≤ m) : parity m (z (n := n) hm) = 0 := by
  simp [parity, z, show 0 < m by omega]

/-- The index `m` has parity `1`. -/
private theorem parity_o (hn : 1 ≤ n) : parity m (o (m := m) hn) = 1 := by
  simp [parity, o]

/-- The indices `0` and `m` differ. -/
private theorem z_ne_o (hm : 1 ≤ m) (hn : 1 ≤ n) : z (n := n) hm ≠ o (m := m) hn := by
  simp [z, o, Fin.ext_iff]; omega

/-- `[E_11, E_{1,m+1}] = E_{1,m+1}`. -/
theorem lie_unit_odd (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (basis m n F (idx m n (z hm) (z hm)) * basis m n F (idx m n (z hm) (o hn)) :
      GeneralLinearLieSuperalgebras m n F) = basis m n F (idx m n (z hm) (o hn)) := by
  refine StructAlg.ext fun c => ?_
  rw [lie_idx_apply, basis_idx_apply, parity_z, parity_o, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne (h := (z_ne_o hm hn).symm)]
  simp

/-- `[E_{1,m+1}, E_11] = -E_{1,m+1}`. -/
theorem lie_odd_unit (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (basis m n F (idx m n (z hm) (o hn)) * basis m n F (idx m n (z hm) (z hm)) :
      GeneralLinearLieSuperalgebras m n F) = -basis m n F (idx m n (z hm) (o hn)) := by
  refine StructAlg.ext fun c => ?_
  rw [lie_idx_apply, StructAlg.neg_apply, basis_idx_apply, parity_z, parity_o,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := (z_ne_o hm hn).symm)]
  simp

/-- `[E_{1,m+1}, E_{m+1,1}] = E_11 + E_{m+1,m+1}`. -/
theorem lie_odd_odd (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (basis m n F (idx m n (z hm) (o hn)) * basis m n F (idx m n (o hn) (z hm)) :
      GeneralLinearLieSuperalgebras m n F) =
      basis m n F (idx m n (z hm) (z hm)) + basis m n F (idx m n (o hn) (o hn)) := by
  refine StructAlg.ext fun c => ?_
  rw [lie_idx_apply, StructAlg.add_apply, basis_idx_apply, basis_idx_apply, parity_z, parity_o,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  simp

/-- `[E_{m+1,1}, E_{1,m+1}] = E_11 + E_{m+1,m+1}`. -/
theorem lie_odd_odd' (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (basis m n F (idx m n (o hn) (z hm)) * basis m n F (idx m n (z hm) (o hn)) :
      GeneralLinearLieSuperalgebras m n F) =
      basis m n F (idx m n (z hm) (z hm)) + basis m n F (idx m n (o hn) (o hn)) := by
  refine StructAlg.ext fun c => ?_
  rw [lie_idx_apply, StructAlg.add_apply, basis_idx_apply, basis_idx_apply, parity_z, parity_o,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  simp [add_comm]

/-- For `m, n ≥ 1`, over every field, the product of `𝔤𝔩(m|n)` is not nilpotent:
`[E_11, E_{1,m+1}] = E_{1,m+1}`. -/
theorem not_isNilpotentAlgebra (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (F : Type*) [Field F] :
    ¬ IsNilpotentAlgebra (GeneralLinearLieSuperalgebras m n F) :=
  not_isNilpotentAlgebra_of_mul_eq_self _ _ ((basis m n F).ne_zero _) (lie_unit_odd hm hn)

/-- For `m, n ≥ 1`, over every field in which `2 ≠ 0`, the product of `𝔤𝔩(m|n)` is not
commutative: `[E_11, E_{1,m+1}] = E_{1,m+1} = -[E_{1,m+1}, E_11]`. -/
theorem not_isCommutative (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) : ¬ IsCommutative (GeneralLinearLieSuperalgebras m n F) := by
  intro h
  have := isCommutative_iff.mp h (basis m n F (idx m n (z hm) (z hm)))
    (basis m n F (idx m n (z hm) (o hn)))
  rw [lie_unit_odd hm hn, lie_odd_unit hm hn] at this
  have h0 := congrFun this (idx m n (z hm) (o hn))
  rw [StructAlg.neg_apply, basis_idx_apply, row_idx, col_idx, Matrix.single_apply,
    ite_eq_left ⟨rfl, rfl⟩]
    at h0
  apply h2
  linear_combination h0

/-- For `m, n ≥ 1`, over every field in which `2 ≠ 0`, the product of `𝔤𝔩(m|n)` is not
anticommutative: `[E_{1,m+1}, E_{m+1,1}] = [E_{m+1,1}, E_{1,m+1}] = E_11 + E_{m+1,m+1} ≠ 0`. -/
theorem not_isAnticommutative (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) : ¬ IsAnticommutative (GeneralLinearLieSuperalgebras m n F) := by
  refine not_isAnticommutative_of_mul_eq _ _ _ (lie_odd_odd hm hn) (lie_odd_odd' hm hn) fun h => ?_
  have h0 := congrFun h (idx m n (z hm) (z hm))
  simp only [StructAlg.add_apply, StructAlg.zero_apply, basis_idx_apply, row_idx, col_idx,
    Matrix.single_apply] at h0
  simp only [true_and, ↓reduceIte, (z_ne_o hm hn).symm, false_and, add_zero] at h0
  apply h2
  linear_combination h0

end GeneralLinearLieSuperalgebras

end Catalogue
