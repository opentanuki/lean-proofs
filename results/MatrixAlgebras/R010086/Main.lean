import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.ToeplitzPlusHankelMatrixVectorProduct

/-! Over every field, the product of an `n × n` Toeplitz-plus-Hankel matrix `(t_{i-j} + h_{i+j})`,
given by its `4n - 4` values, and a vector has tensor rank at least `4n - 4`. The map from the
values to the matrix is injective: the values `t_0, t_{±1}` are entries next to the corner, each
Hankel value `h_s` is an entry on the antidiagonal `s` next to the main diagonal together with `t_0`
or `t_1`, and each remaining Toeplitz value `t_d` is an entry in the first row or column together
with a Hankel value, which gives a triangular system. -/

namespace MatrixAlgebras.R010086

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The row of the entry of the matrix that witnesses the coordinate `a`: the first row or the
first column of a diagonal for a Toeplitz coordinate, and the middle of an antidiagonal for a Hankel
coordinate. -/
def witnessRow (n : ℕ) (a : Fin (4 * n - 4)) : Fin n :=
  if h1 : (a : ℕ) < 2 * n - 1 then
    (if h2 : n - 1 ≤ (a : ℕ) then ⟨a - (n - 1), by omega⟩ else ⟨0, by omega⟩)
  else ⟨((a : ℕ) - (2 * n - 3) + 1) / 2, by have := a.isLt; omega⟩

/-- The column of the entry of the matrix that witnesses the coordinate `a`. -/
def witnessCol (n : ℕ) (a : Fin (4 * n - 4)) : Fin n :=
  if h1 : (a : ℕ) < 2 * n - 1 then
    (if h2 : n - 1 ≤ (a : ℕ) then ⟨0, by omega⟩ else ⟨n - 1 - a, by omega⟩)
  else ⟨((a : ℕ) - (2 * n - 3)) / 2, by have := a.isLt; omega⟩

/-- The three cases of the witnessing entry: below the main diagonal, above it, and on an
antidiagonal. -/
theorem witness_cases (n : ℕ) (a : Fin (4 * n - 4)) :
    ((a : ℕ) < 2 * n - 1 ∧ n - 1 ≤ (a : ℕ) ∧ (witnessRow n a : ℕ) = a - (n - 1) ∧
      (witnessCol n a : ℕ) = 0) ∨
    ((a : ℕ) < 2 * n - 1 ∧ (a : ℕ) < n - 1 ∧ (witnessRow n a : ℕ) = 0 ∧
      (witnessCol n a : ℕ) = n - 1 - a) ∨
    (2 * n - 1 ≤ (a : ℕ) ∧ (witnessRow n a : ℕ) = ((a : ℕ) - (2 * n - 3) + 1) / 2 ∧
      (witnessCol n a : ℕ) = ((a : ℕ) - (2 * n - 3)) / 2) := by
  unfold witnessRow witnessCol
  split_ifs with h1 h2 <;> dsimp only <;> omega

/-- The coefficient of the coordinate `a` in the entry `(i, j)` of the matrix: `1` for the Toeplitz
value `t_{i-j}` and `1` for the Hankel value `h_{i+j+2}` when `i + j ≥ 2`. -/
theorem coefficient (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] (a : Fin (4 * n - 4)) (i j : Fin n) :
    toeplitzPlusHankelMatrixVectorProduct F n hn (Pi.single a 1) (Pi.single j 1) i =
      (if (a : ℕ) = i + (n - 1) - j then 1 else 0) +
        (if 2 ≤ (i : ℕ) + j ∧ (a : ℕ) = 2 * n - 3 + i + j then 1 else 0) := by
  simp only [toeplitzPlusHankelMatrixVectorProduct, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one]
    congr 1
    · simp [Pi.single_apply, Fin.ext_iff, eq_comm]
    · by_cases h : 2 ≤ (i : ℕ) + j
      · simp [h, Pi.single_apply, Fin.ext_iff, eq_comm]
      · simp [h]
  · intro j' _ hj'
    simp [Pi.single_eq_of_ne hj']
  · simp

/-- Over every field `F`, for `n ≥ 2`, the product of an `n × n` Toeplitz-plus-Hankel matrix over
`F`, given by its `4 n - 4` values, and a vector has tensor rank at least `4 * n - 4`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    4 * n - 4 ≤ bilinearRank (toeplitzPlusHankelMatrixVectorProduct F n hn) := by
  let r : Fin (4 * n - 4) → ℕ := fun a =>
    if (a : ℕ) < 2 * n - 1 then (if n - 2 ≤ (a : ℕ) ∧ (a : ℕ) ≤ n then 0 else 2) else 1
  have h := card_le_bilinearRank_of_triangular (Pi.basisFun F (Fin (4 * n - 4)))
    (toeplitzPlusHankelMatrixVectorProduct F n hn) (fun a => Pi.single (witnessCol n a) 1)
    (fun a => LinearMap.proj (witnessRow n a)) r (fun a => ?_) (fun a a' hne hz => ?_)
  · rwa [Fintype.card_fin] at h
  · simp only [Pi.basisFun_apply, LinearMap.coe_proj, Function.eval, coefficient]
    have ha := a.isLt
    rcases witness_cases n a with h' | h' | h'
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
  · simp only [Pi.basisFun_apply, LinearMap.coe_proj, Function.eval, coefficient] at hz
    have ha := a.isLt
    have ha' := a'.isLt
    have hne' : (a' : ℕ) ≠ a := fun h => hne (Fin.ext h)
    have hz' : (a' : ℕ) = (witnessRow n a : ℕ) + (n - 1) - witnessCol n a ∨
        (2 ≤ (witnessRow n a : ℕ) + witnessCol n a ∧
          (a' : ℕ) = 2 * n - 3 + witnessRow n a + witnessCol n a) := by
      by_cases h1 : (a' : ℕ) = (witnessRow n a : ℕ) + (n - 1) - witnessCol n a
      · exact Or.inl h1
      · by_cases h2 : 2 ≤ (witnessRow n a : ℕ) + witnessCol n a ∧
            (a' : ℕ) = 2 * n - 3 + witnessRow n a + witnessCol n a
        · exact Or.inr h2
        · rw [ite_eq_right h1, ite_eq_right h2] at hz
          simp at hz
    simp only [r]
    rcases hz' with h1 | h1 <;> rcases witness_cases n a with h' | h' | h' <;> split_ifs <;> omega

end MatrixAlgebras.R010086
