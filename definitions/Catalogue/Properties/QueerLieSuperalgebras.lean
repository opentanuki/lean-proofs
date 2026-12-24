import Catalogue.QueerLieSuperalgebras
import Catalogue.Properties.Support.Lie

/-! Basic properties of the queer Lie superalgebras `𝔮(n)`, the record O000220, in the basis of the
even elements `X_ij := ((E_ij, 0), (0, E_ij))` followed by the odd elements
`Y_ij := ((0, E_ij), (E_ij, 0))`, whose product is the supercommutator
`[X, Y] = XY - (-1)^{|X||Y|} YX` (indices from `1`).

* For `n ≥ 1`, `[Y_11, Y_11] = 2 Y_11^2 = 2 X_11` (`lie_odd_self_apply`), so over every field in
  which `2 ≠ 0` the product is not anticommutative (`not_isAnticommutative`): odd elements can have
  nonzero squares.
* For `n ≥ 2`, `[X_11, X_12] = X_12` (`lie_even_even`), so the product is not nilpotent
  (`not_isNilpotentAlgebra`), and since `[X_12, X_11] = -X_12`, over every field in which `2 ≠ 0`
  it is not commutative (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace QueerLieSuperalgebras

variable {n : ℕ} {F : Type*} [Field F]

/-- The matrix units multiply as `E_ij E_kl = δ_jk E_il`. -/
private theorem unitMat_mul (i j k l : ℕ) (hj : j < n) :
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

/-- The block matrix of the even basis element `X_ij` at an index `a < n^2`. -/
private theorem basisMat_even {a : ℕ} (ha : a < n ^ 2) :
    basisMat n F a = Matrix.fromBlocks (unitMat n F (a / n) (a % n)) 0 0
      (unitMat n F (a / n) (a % n)) := by
  simp only [basisMat, pos, Nat.not_le.mpr ha, ↓reduceIte]

/-- The block matrix of the odd basis element `Y_11` at the index `n^2`. -/
private theorem basisMat_odd_zero :
    basisMat n F (n ^ 2) = Matrix.fromBlocks 0 (unitMat n F 0 0) (unitMat n F 0 0) 0 := by
  simp only [basisMat, pos, le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_div, Nat.pow_mod,
    Nat.mod_self, zero_pow two_ne_zero, Nat.zero_mod]

/-- The coordinate at an even index `c < n^2` of a block-diagonal matrix `((A, 0), (0, A))`. -/
private theorem coord_diag_even {c : ℕ} (hc : c < n ^ 2) (A : Matrix (Fin n) (Fin n) F) :
    coord n c (Matrix.fromBlocks A 0 0 A) =
      ∑ r : Fin n, ∑ s : Fin n, if (r : ℕ) = c / n ∧ (s : ℕ) = c % n then A r s else 0 := by
  simp only [coord, pos, Nat.not_le.mpr hc, ↓reduceIte, Matrix.fromBlocks_apply₁₁]

/-- The coordinate at an odd index `c ≥ n^2` of a block-diagonal matrix `((A, 0), (0, A))` is
`0`. -/
private theorem coord_diag_odd {c : ℕ} (hc : n ^ 2 ≤ c) (A : Matrix (Fin n) (Fin n) F) :
    coord n c (Matrix.fromBlocks A 0 0 A) = 0 := by
  simp [coord, hc]

/-- The coordinate at `c` of a basis element. -/
private theorem basis_apply' (a c : Fin (2 * n ^ 2)) : basis n F a c = if a = c then 1 else 0 :=
  StructAlg.basis_apply a c

/-- For `n ≥ 1`, the coordinate of `[Y_11, Y_11]` along `X_11` is `2`. -/
theorem lie_odd_self_apply (hn : 1 ≤ n) :
    (basis n F ⟨n ^ 2, by have := pow_pos (show 0 < n by omega) 2; omega⟩ *
      basis n F ⟨n ^ 2, by have := pow_pos (show 0 < n by omega) 2; omega⟩ :
        QueerLieSuperalgebras n F)
        ⟨0, by have := pow_pos (show 0 < n by omega) 2; omega⟩ = 2 := by
  have hn2 : 0 < n ^ 2 := pow_pos (by omega) 2
  rw [basis, StructAlg.basis_mul_basis_apply]
  simp only [tensor, parity, le_refl, ↓reduceIte, basisMat_odd_zero, Matrix.fromBlocks_multiply,
    unitMat_mul (n := n) (F := F) 0 0 0 0 hn, ↓reduceIte, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero]
  simp only [mul_one, pow_one, neg_smul, one_smul, sub_neg_eq_add, Matrix.fromBlocks_add,
    add_zero]
  rw [coord_diag_even hn2]
  rw [Finset.sum_eq_single ⟨0, hn⟩ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
    rw [ite_eq_right fun h => hr (Fin.ext (by simpa using h.1))]) (by simp)]
  rw [Finset.sum_eq_single ⟨0, hn⟩ (fun s _ hs => by
    rw [ite_eq_right fun h => hs (Fin.ext (by simpa using h.2))]) (by simp)]
  simp [unitMat]
  norm_num

/-- For `n ≥ 1`, over every field in which `2 ≠ 0`, the product of `𝔮(n)` is not
anticommutative: `[Y_11, Y_11] = 2 X_11 ≠ 0`. -/
theorem not_isAnticommutative (n : ℕ) (hn : 1 ≤ n) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    ¬ IsAnticommutative (QueerLieSuperalgebras n F) := by
  intro h
  have := congrFun (h (basis n F ⟨n ^ 2, by have := pow_pos (show 0 < n by omega) 2; omega⟩))
    ⟨0, by have := pow_pos (show 0 < n by omega) 2; omega⟩
  rw [lie_odd_self_apply hn, StructAlg.zero_apply] at this
  exact h2 this

/-- For `n ≥ 2`, `[X_11, X_12] = X_12`. -/
theorem lie_even_even (hn : 2 ≤ n) :
    (basis n F ⟨0, by nlinarith⟩ * basis n F ⟨1, by nlinarith⟩ : QueerLieSuperalgebras n F) =
      basis n F ⟨1, by nlinarith⟩ := by
  have hn2 : 1 < n ^ 2 := by nlinarith
  have hb0 : basisMat n F 0 = Matrix.fromBlocks (unitMat n F 0 0) 0 0 (unitMat n F 0 0) := by
    rw [basisMat_even (by omega), Nat.zero_div, Nat.zero_mod]
  have hb1 : basisMat n F 1 = Matrix.fromBlocks (unitMat n F 0 1) 0 0 (unitMat n F 0 1) := by
    rw [basisMat_even hn2, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hp0 : parity n 0 = 0 := by simp only [parity, show ¬ n ^ 2 ≤ 0 by omega, ↓reduceIte]
  have hp1 : parity n 1 = 0 := by simp only [parity, show ¬ n ^ 2 ≤ 1 by omega, ↓reduceIte]
  refine StructAlg.ext fun c => ?_
  rw [basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  simp only [tensor, hb0, hb1, hp0, hp1, Matrix.fromBlocks_multiply,
    unitMat_mul (n := n) (F := F) 0 0 0 1 (by omega),
    unitMat_mul (n := n) (F := F) 0 1 0 0 (by omega), one_ne_zero, ↓reduceIte,
    Matrix.zero_mul, add_zero, zero_add, mul_zero, pow_zero, one_smul,
    Matrix.fromBlocks_zero, sub_zero]
  by_cases hc : n ^ 2 ≤ (c : ℕ)
  · rw [coord_diag_odd hc, ite_eq_right fun h => by rw [← h] at hc; simp at hc; omega]
  · push Not at hc
    rw [coord_diag_even hc]
    by_cases h1c : ((⟨1, by nlinarith⟩ : Fin (2 * n ^ 2)) = c)
    · subst h1c
      simp only [Nat.div_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 1 < n by omega),
        ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
        rw [ite_eq_right fun h => hr (Fin.ext h.1)]) (by simp)]
      rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun s _ hs => by
        rw [ite_eq_right fun h => hs (Fin.ext h.2)]) (by simp)]
      simp [unitMat]
    · rw [ite_eq_right h1c]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hrs : (r : ℕ) = (c : ℕ) / n ∧ (s : ℕ) = (c : ℕ) % n
      · rw [ite_eq_left hrs]
        simp only [unitMat]
        refine ite_eq_right fun h => h1c (Fin.ext ?_)
        have hdm := Nat.div_add_mod (c : ℕ) n
        rw [← hrs.1, ← hrs.2, h.1, h.2] at hdm
        simp only [mul_zero, zero_add] at hdm
        exact hdm
      · exact ite_eq_right hrs

/-- For `n ≥ 2`, over every field, the product of `𝔮(n)` is not nilpotent: `[X_11, X_12] = X_12`. -/
theorem not_isNilpotentAlgebra (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬ IsNilpotentAlgebra (QueerLieSuperalgebras n F) :=
  not_isNilpotentAlgebra_of_mul_eq_self _ _ ((basis n F).ne_zero _) (lie_even_even hn)

/-- For `n ≥ 2`, the coordinate of `[X_12, X_11]` along `X_12` is `-1`. -/
theorem lie_even_even'_apply (hn : 2 ≤ n) :
    (basis n F ⟨1, by nlinarith⟩ * basis n F ⟨0, by nlinarith⟩ : QueerLieSuperalgebras n F)
      ⟨1, by nlinarith⟩ = -1 := by
  have hn2 : 1 < n ^ 2 := by nlinarith
  have hb0 : basisMat n F 0 = Matrix.fromBlocks (unitMat n F 0 0) 0 0 (unitMat n F 0 0) := by
    rw [basisMat_even (by omega), Nat.zero_div, Nat.zero_mod]
  have hb1 : basisMat n F 1 = Matrix.fromBlocks (unitMat n F 0 1) 0 0 (unitMat n F 0 1) := by
    rw [basisMat_even hn2, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hp0 : parity n 0 = 0 := by simp only [parity, show ¬ n ^ 2 ≤ 0 by omega, ↓reduceIte]
  have hp1 : parity n 1 = 0 := by simp only [parity, show ¬ n ^ 2 ≤ 1 by omega, ↓reduceIte]
  rw [basis, StructAlg.basis_mul_basis_apply]
  simp only [tensor, hb0, hb1, hp0, hp1, Matrix.fromBlocks_multiply,
    unitMat_mul (n := n) (F := F) 0 0 0 1 (by omega),
    unitMat_mul (n := n) (F := F) 0 1 0 0 (by omega), one_ne_zero, ↓reduceIte,
    Matrix.zero_mul, add_zero, zero_add, mul_zero, pow_zero, one_smul,
    Matrix.fromBlocks_zero, zero_sub]
  rw [Matrix.fromBlocks_neg, neg_zero]
  have := coord_diag_even (F := F) (n := n) (c := 1) hn2 (-unitMat n F 0 1)
  rw [this, Nat.div_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
    rw [ite_eq_right fun h => hr (Fin.ext h.1)]) (by simp)]
  rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun s _ hs => by
    rw [ite_eq_right fun h => hs (Fin.ext h.2)]) (by simp)]
  simp [unitMat]

/-- For `n ≥ 2`, over every field in which `2 ≠ 0`, the product of `𝔮(n)` is not commutative:
`[X_11, X_12] = X_12`, while the coordinate of `[X_12, X_11]` along `X_12` is `-1`. -/
theorem not_isCommutative (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    ¬ IsCommutative (QueerLieSuperalgebras n F) := by
  intro h
  have := congrFun (isCommutative_iff.mp h (basis n F ⟨0, by nlinarith⟩)
    (basis n F ⟨1, by nlinarith⟩)) ⟨1, by nlinarith⟩
  rw [lie_even_even hn, lie_even_even'_apply hn, basis_apply', ite_eq_left rfl] at this
  apply h2
  linear_combination this

end QueerLieSuperalgebras

end Catalogue
