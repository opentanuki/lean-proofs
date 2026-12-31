import Catalogue.NortonAlgebrasGrassmannGraphs
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.DiagonalMinor

/-! The squares of the basis vectors are c_P ⋆ c_P = (1 - 2α) c_P with 1 - 2α ≠ 0, so every coordinate of both factors occurs in the product, and every program for the outputs performs at least as many operations as the dimension. -/

namespace NortonAlgebrasGrassmannGraphs.R004428
open OpenTanuki OpenTanuki.Phase1 Catalogue Catalogue.NortonAlgebrasGrassmannGraphs

/-- Gaussian binomial coefficients `[a, b]_q` with `b ≤ a` are `1` modulo `q`. -/
theorem gaussBinom_mod {q : ℕ} (hq : 2 ≤ q) : ∀ a b, b ≤ a → gaussBinom q a b % q = 1
  | _, 0, _ => by simp [gaussBinom, Nat.mod_eq_of_lt (by omega : 1 < q)]
  | 0, _ + 1, h => by omega
  | a + 1, b + 1, h => by
    have e : gaussBinom q (a + 1) (b + 1) = gaussBinom q a b + q * (q ^ b * gaussBinom q a (b + 1)) := by
      rw [gaussBinom, pow_succ]; ring
    rw [e, Nat.add_mul_mod_self_left, gaussBinom_mod hq a b (by omega)]

/-- Gaussian binomial coefficients `[a, b]_q` with `a < b` vanish. -/
theorem gaussBinom_eq_zero (q : ℕ) : ∀ a b, a < b → gaussBinom q a b = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => by simp [gaussBinom]
  | a + 1, b + 1, h => by
    rw [gaussBinom, gaussBinom_eq_zero q a b (by omega), gaussBinom_eq_zero q a (b + 1) (by omega)]
    simp

/-- `[n, k]_q ≠ 2 [n - 1, k - 1]_q` unless `[n, k]_q = 0`. -/
theorem gaussBinom_ne_two_mul {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) (h0 : gaussBinom q n k ≠ 0) :
    gaussBinom q n k ≠ 2 * gaussBinom q (n - 1) (k - 1) := by
  rcases k with _ | k
  · simp [gaussBinom]
  rcases n with _ | n
  · simp [gaussBinom] at h0
  simp only [Nat.add_sub_cancel]
  rw [gaussBinom] at h0 ⊢
  intro h
  have he : q ^ (k + 1) * gaussBinom q n (k + 1) = gaussBinom q n k := by omega
  by_cases hkn : k ≤ n
  · have hm := gaussBinom_mod hq n k hkn
    have hdv : q ∣ q ^ (k + 1) * gaussBinom q n (k + 1) :=
      Dvd.dvd.mul_right (dvd_pow_self q (by omega)) _
    rw [← he, Nat.mod_eq_zero_of_dvd hdv] at hm
    omega
  · have hz := gaussBinom_eq_zero q n k (by omega)
    rw [hz] at he
    exact h0 (by rw [hz, he])

/-- The diagonal coefficient `1 - 2α` of the Norton product is nonzero. -/
theorem one_sub_two_alpha_ne_zero {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) (F : Type*) [Field F]
    [CharZero F] : 1 - 2 * alpha n k q F ≠ 0 := by
  unfold alpha
  by_cases h0 : gaussBinom q n k = 0
  · simp [h0]
  · have h0' : (gaussBinom q n k : F) ≠ 0 := by exact_mod_cast h0
    intro h
    apply gaussBinom_ne_two_mul hq n k h0
    have h' : (gaussBinom q n k : F) = 2 * gaussBinom q (n - 1) (k - 1) := by
      field_simp at h
      linear_combination h
    exact_mod_cast h'

theorem two_le_of_equiv {q : ℕ} {K : Type*} [Field K] (σ : Fin q ≃ K) : 2 ≤ q := by
  have h1 := (σ.symm 0).isLt
  have h2 := (σ.symm 1).isLt
  have hne : σ.symm 0 ≠ σ.symm 1 := fun h => zero_ne_one (σ.symm.injective h)
  have hv : (σ.symm 0 : ℕ) ≠ (σ.symm 1 : ℕ) := fun h => hne (Fin.ext h)
  omega

/-- The squares of the basis vectors: `c_P ⋆ c_P = (1 - 2α) c_P`. -/
theorem tensor_diag (n k q : ℕ) {K : Type*} [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*)
    [Field F] [CharZero F] (a c : Fin ((q ^ n - 1) / (q - 1) - 1)) :
    tensor n k q K σ F a a c = if c = a then 1 - 2 * alpha n k q F else 0 := by
  have ha : (q ^ n - 1) / (q - 1) - 1 ≠ (a : ℕ) := (Fin.is_lt a).ne'
  simp only [tensor, spanCoeff, ite_true, ha, ite_false, sub_zero, Fin.val_inj]

theorem le_borderRank_tensor (n k q : ℕ) {K : Type*} [Field K] [DecidableEq K] (σ : Fin q ≃ K)
    (F : Type*) [Field F] [CharZero F] :
    (q ^ n - 1) / (q - 1) - 1 ≤ borderRank (tensor n k q K σ F) := by
  rw [← borderRank_cycle, ← borderRank_cycle]
  refine le_borderRank_of_diagonal_first _ id (fun t => (t, t))
    (fun _ => 1 - 2 * alpha n k q F) (fun _ => one_sub_two_alpha_ne_zero (two_le_of_equiv σ) n k F)
    fun t t' => ?_
  simp only [Tensor.cycle, id, tensor_diag]

theorem value_le (n q : ℕ) (hq : 2 ≤ q) :
    ((q : ℚ) ^ n - 1) / ((q : ℚ) - 1) - 1 ≤ (((q ^ n - 1) / (q - 1) - 1 : ℕ) : ℚ) := by
  have hd : q - 1 ∣ q ^ n - 1 := Nat.sub_one_dvd_pow_sub_one q n
  have hq1 : ((q - 1 : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; omega
  have e : (((q ^ n - 1) / (q - 1) : ℕ) : ℚ) = ((q : ℚ) ^ n - 1) / ((q : ℚ) - 1) := by
    rw [Nat.cast_div hd hq1, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    ring
  rw [← e]
  rcases Nat.eq_zero_or_pos ((q ^ n - 1) / (q - 1)) with h | h
  · rw [h]; simp
  · rw [Nat.cast_sub h]; simp

theorem main (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) [CharZero ℂ] :
    (((((q : ℚ) ^ n) - (1 : ℚ)) / ((q : ℚ) - (1 : ℚ))) - (1 : ℚ)) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.NortonAlgebrasGrassmannGraphs.basis n k q K σ ℂ) (Catalogue.NortonAlgebrasGrassmannGraphs.basis n k q K σ ℂ) (Catalogue.NortonAlgebrasGrassmannGraphs.basis n k q K σ ℂ) (Catalogue.nortonGrassmannProduct n k q K σ ℂ)) : ℕ) : ℚ) := by
  classical
  refine (value_le n q (two_le_of_equiv σ)).trans ?_
  rw [Nat.cast_le]
  have hT : coordinatePolynomialsIn (NortonAlgebrasGrassmannGraphs.basis n k q K σ ℂ)
      (NortonAlgebrasGrassmannGraphs.basis n k q K σ ℂ)
      (NortonAlgebrasGrassmannGraphs.basis n k q K σ ℂ) (nortonGrassmannProduct n k q K σ ℂ) =
      (tensor n k q K σ ℂ).bilinearPolynomial := by
    unfold coordinatePolynomialsIn
    exact congrArg Tensor.bilinearPolynomial (StructAlg.structureTensor_basis)
  rw [hT]
  have hd := one_sub_two_alpha_ne_zero (two_le_of_equiv σ) n k ℂ
  have h := Tensor.add_le_totalComplexity_of_forall (tensor n k q K σ ℂ)
    (fun i => ⟨i, i, by simp [tensor_diag, hd]⟩) (fun j => ⟨j, j, by simp [tensor_diag, hd]⟩)
  omega

end NortonAlgebrasGrassmannGraphs.R004428