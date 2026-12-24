import Catalogue.OrthosymplecticLieSuperalgebras
import Catalogue.Properties.Support.Lie

/-! Basic properties of the orthosymplectic Lie superalgebras `𝔬𝔰𝔭(1|2n)`, the record O000219, for
`n ≥ 1` over every field `F` of characteristic other than two, in the record's basis, whose product
is the supercommutator `[X, Y] = XY - (-1)^{|X||Y|} YX` (indices from `0`, as in the record's
matrices).

* For the odd element `x_1 = E_10 - E_{0,n+1}`, `[x_1, x_1] = 2 x_1^2 = -2 E_{1,n+1}`, whose
  coordinate along the basis element `2 E_{1,n+1}` is `-1` (`lie_odd_self_apply`), so the product
  is not anticommutative (`not_isAnticommutative`): odd elements can have nonzero squares.
* For the even element `h = E_11 - E_{n+1,n+1}`, `[h, x_1] = x_1` and `[x_1, h] = -x_1`, whose
  coordinates along `x_1` are `1` and `-1` (`lie_even_odd_apply`, `lie_odd_even_apply`), so the
  product is not commutative (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace OrthosymplecticLieSuperalgebras

variable {n : ℕ} {F : Type*} [Field F]

/-- The matrix units multiply as `E_ij E_kl = δ_jk E_il`. -/
private theorem unitMat_mul (i j k l : ℕ) (hj : j < 2 * n + 1) :
    unitMat n F i j * unitMat n F k l = if j = k then unitMat n F i l else 0 := by
  ext r s
  simp only [Matrix.mul_apply, unitMat]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun t _ ht => by
      rw [ite_eq_right fun h => ht (Fin.ext h.2), zero_mul])
      (by simp)]
    by_cases h1 : (r : ℕ) = i <;> by_cases h2 : (s : ℕ) = l <;> simp [h1, h2, unitMat]
  · exact Finset.sum_eq_zero fun t _ => by
      by_cases h : (t : ℕ) = j
      · simp [h, hjk]
      · simp [h]

/-- The entry of a matrix at a position inside it. -/
private theorem entry_eq (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F) {i j : ℕ}
    (hi : i < 2 * n + 1) (hj : j < 2 * n + 1) : entry n M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [entry, Finset.sum_eq_single ⟨i, hi⟩ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
    rw [ite_eq_right fun h => hr (Fin.ext h.1)]) (by simp)]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun s _ hs => by
    rw [ite_eq_right fun h => hs (Fin.ext h.2)]) (by simp)]
  simp

variable [Invertible (2 : F)]

/-- The number of pairs `(i, j)` with `1 ≤ i ≤ j ≤ n` is positive for `n ≥ 1`. -/
private theorem tri_pos (hn : 1 ≤ n) : 0 < tri n := by
  unfold tri
  exact Nat.div_pos (by nlinarith) (by norm_num)

/-- The first pair `(i, j)` with `1 ≤ i ≤ j ≤ n` is `(1, 1)`. -/
private theorem upperPairs_getD_zero (hn : 1 ≤ n) : (upperPairs n).getD 0 (0, 0) = (1, 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp [upperPairs, List.range_succ_eq_map]

/-- The index `n^2 + 2 tri(n)` of the odd element `x_1`. -/
def oddIdx (n : ℕ) : ℕ := n ^ 2 + 2 * tri n

/-- The index of `x_1` is inside the basis. -/
private theorem oddIdx_lt (hn : 1 ≤ n) : oddIdx n < n * (2 * n + 1) + 2 * n := by
  have : n * (2 * n + 1) = n ^ 2 + 2 * tri n := by
    unfold tri
    have h2 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    obtain ⟨k, hk⟩ := h2
    rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  unfold oddIdx
  omega

omit [Invertible (2 : F)] in
/-- The basis matrix of `h = E_11 - E_{n+1,n+1}` at the index `0`. -/
private theorem basisMat_zero (hn : 1 ≤ n) :
    basisMat n F 0 = unitMat n F 1 1 - unitMat n F (n + 1) (n + 1) := by
  simp only [basisMat, show 0 < n ^ 2 from pow_pos (by omega) 2, ↓reduceIte, Nat.zero_div,
    Nat.zero_mod, zero_add]

omit [Invertible (2 : F)] in
/-- The basis matrix of `x_1 = E_10 - E_{0,n+1}`. -/
private theorem basisMat_odd (hn : 1 ≤ n) :
    basisMat n F (oddIdx n) = unitMat n F 1 0 - unitMat n F 0 (n + 1) := by
  have ht := tri_pos hn
  simp only [basisMat, oddIdx, show ¬ n ^ 2 + 2 * tri n < n ^ 2 by omega,
    show ¬ n ^ 2 + 2 * tri n < n ^ 2 + tri n by omega,
    show ¬ n ^ 2 + 2 * tri n < n ^ 2 + 2 * tri n by omega, ↓reduceIte,
    show n ^ 2 + 2 * tri n - n ^ 2 - 2 * tri n + 1 = 1 by omega, hn]

/-- The parity of `h` is `0`. -/
private theorem parity_zero (hn : 1 ≤ n) : parity n 0 = 0 := by
  have : 0 < n ^ 2 := pow_pos (by omega) 2
  simp only [parity, show ¬ n ^ 2 + 2 * tri n ≤ 0 by omega, ↓reduceIte]

/-- The parity of `x_1` is `1`. -/
private theorem parity_odd : parity n (oddIdx n) = 1 := by
  simp [parity, oddIdx]

/-- The coordinate along `x_1` of a matrix is its entry `(1, 0)`. -/
private theorem coord_odd (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F) :
    coord n (oddIdx n) M = entry n M 1 0 := by
  simp only [coord, oddIdx, show ¬ n ^ 2 + 2 * tri n < n ^ 2 + 2 * tri n by omega,
    show ¬ n ^ 2 + 2 * tri n < n ^ 2 + tri n by omega, show ¬ n ^ 2 + 2 * tri n < n ^ 2 by omega,
    ↓reduceIte, show n ^ 2 + 2 * tri n - n ^ 2 - 2 * tri n + 1 = 1 by omega]

/-- The index `n^2` of the basis element `2 E_{1,n+1}` is inside the basis. -/
private theorem sq_lt (hn : 1 ≤ n) : n ^ 2 < n * (2 * n + 1) + 2 * n := by
  have := oddIdx_lt hn
  have := tri_pos hn
  unfold oddIdx at *
  omega

/-- For `n ≥ 1`, the coordinate of `[x_1, x_1]` along the basis element `2 E_{1,n+1}` at the index
`n^2` is `-1`. -/
theorem lie_odd_self_apply (hn : 1 ≤ n) :
    (basis n F ⟨oddIdx n, oddIdx_lt hn⟩ * basis n F ⟨oddIdx n, oddIdx_lt hn⟩ :
      OrthosymplecticLieSuperalgebras n F) ⟨n ^ 2, sq_lt hn⟩ = -1 := by
  have ht := tri_pos hn
  rw [basis, StructAlg.basis_mul_basis_apply]
  simp only [tensor, basisMat_odd hn, parity_odd, coord]
  simp only [lt_irrefl, ↓reduceIte, show n ^ 2 < n ^ 2 + tri n by omega, Nat.sub_self,
    upperPairs_getD_zero hn]
  rw [entry_eq _ (by omega) (by omega)]
  simp only [mul_one, pow_one, neg_smul, one_smul, sub_neg_eq_add, sub_mul, mul_sub,
    unitMat_mul (n := n) (F := F) _ _ _ _ (show 0 < 2 * n + 1 by omega),
    unitMat_mul (n := n) (F := F) _ _ _ _ (show n + 1 < 2 * n + 1 by omega)]
  simp only [show n + 1 ≠ 1 by omega, show n + 1 ≠ 0 by omega, ↓reduceIte,
    Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, unitMat]
  simp only [and_self, ↓reduceIte, invOf_eq_inv]
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  simp
  rw [show (-1 + -1 : F) = -2 by ring, mul_neg, inv_mul_cancel₀ h2]

/-- For `n ≥ 1`, the product of `𝔬𝔰𝔭(1|2n)` is not anticommutative: `[x_1, x_1] ≠ 0`. -/
theorem not_isAnticommutative (n : ℕ) (hn : 1 ≤ n) (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬ IsAnticommutative (OrthosymplecticLieSuperalgebras n F) := by
  intro h
  have := congrFun (h (basis n F ⟨oddIdx n, oddIdx_lt hn⟩)) ⟨n ^ 2, sq_lt hn⟩
  rw [lie_odd_self_apply hn, StructAlg.zero_apply] at this
  exact one_ne_zero (neg_eq_zero.mp this)

/-- For `n ≥ 1`, the coordinate of `[h, x_1]` along `x_1` is `1`. -/
theorem lie_even_odd_apply (hn : 1 ≤ n) :
    (basis n F ⟨0, by have := oddIdx_lt hn; omega⟩ * basis n F ⟨oddIdx n, oddIdx_lt hn⟩ :
      OrthosymplecticLieSuperalgebras n F) ⟨oddIdx n, oddIdx_lt hn⟩ = 1 := by
  rw [basis, StructAlg.basis_mul_basis_apply]
  simp only [tensor, basisMat_zero hn, basisMat_odd hn, parity_zero hn, parity_odd, coord_odd,
    zero_mul, pow_zero, one_smul]
  rw [entry_eq _ (by omega) (by omega)]
  simp only [sub_mul, mul_sub,
    unitMat_mul (n := n) (F := F) _ _ _ _ (show 1 < 2 * n + 1 by omega),
    unitMat_mul (n := n) (F := F) _ _ _ _ (show 0 < 2 * n + 1 by omega),
    unitMat_mul (n := n) (F := F) _ _ _ _ (show n + 1 < 2 * n + 1 by omega)]
  simp only [show n + 1 ≠ 1 by omega, show n + 1 ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega,
    show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ n + 1 by omega, ↓reduceIte, Matrix.sub_apply,
    Matrix.zero_apply, unitMat]
  simp

/-- For `n ≥ 1`, the coordinate of `[x_1, h]` along `x_1` is `-1`. -/
theorem lie_odd_even_apply (hn : 1 ≤ n) :
    (basis n F ⟨oddIdx n, oddIdx_lt hn⟩ * basis n F ⟨0, by have := oddIdx_lt hn; omega⟩ :
      OrthosymplecticLieSuperalgebras n F) ⟨oddIdx n, oddIdx_lt hn⟩ = -1 := by
  rw [basis, StructAlg.basis_mul_basis_apply]
  simp only [tensor, basisMat_zero hn, basisMat_odd hn, parity_zero hn, parity_odd, coord_odd,
    mul_zero, pow_zero, one_smul]
  rw [entry_eq _ (by omega) (by omega)]
  simp only [sub_mul, mul_sub,
    unitMat_mul (n := n) (F := F) _ _ _ _ (show 1 < 2 * n + 1 by omega),
    unitMat_mul (n := n) (F := F) _ _ _ _ (show 0 < 2 * n + 1 by omega),
    unitMat_mul (n := n) (F := F) _ _ _ _ (show n + 1 < 2 * n + 1 by omega)]
  simp only [show n + 1 ≠ 1 by omega, show n + 1 ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega,
    show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ n + 1 by omega, ↓reduceIte, Matrix.sub_apply,
    Matrix.zero_apply, unitMat]
  simp

/-- For `n ≥ 1`, the product of `𝔬𝔰𝔭(1|2n)` is not commutative: the coordinates of `[h, x_1]` and
`[x_1, h]` along `x_1` are `1` and `-1`. -/
theorem not_isCommutative (n : ℕ) (hn : 1 ≤ n) (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬ IsCommutative (OrthosymplecticLieSuperalgebras n F) := by
  intro h
  have := congrFun (isCommutative_iff.mp h (basis n F ⟨0, by have := oddIdx_lt hn; omega⟩)
    (basis n F ⟨oddIdx n, oddIdx_lt hn⟩)) ⟨oddIdx n, oddIdx_lt hn⟩
  rw [lie_even_odd_apply hn, lie_odd_even_apply hn] at this
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  apply h2
  linear_combination this

end OrthosymplecticLieSuperalgebras

end Catalogue
