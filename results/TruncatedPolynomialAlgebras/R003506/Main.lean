import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Algebra.Structure
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.ZMod.Basic

/-! Over the field with 2 elements, multiplication in `𝔽_2[x]/(x^11)` has tensor rank at most `36`. In the basis
`1, x, …, x^10` the structure constants are `1` exactly when the exponents add up, and an explicit decomposition
over `ZMod 2` with `36` terms, checked entry by entry, is mapped to the field. -/

namespace TruncatedPolynomialAlgebras.R003506
open OpenTanuki Catalogue Polynomial

theorem coeff_mod (R : Type) [Field R] (n : ℕ) (i j k : Fin n) :
    ((X ^ (i : ℕ) * X ^ (j : ℕ) : R[X]) %ₘ X ^ n).coeff k = if (i : ℕ) + j = k then 1 else 0 := by
  rw [← pow_add]
  by_cases h : (i : ℕ) + j < n
  · rw [(modByMonic_eq_self_iff (monic_X_pow n)).mpr (by rw [degree_X_pow, degree_X_pow]; exact_mod_cast h),
      coeff_X_pow]
    simp [eq_comm]
  · have hz : (X ^ ((i : ℕ) + j) : R[X]) %ₘ X ^ n = 0 := by
      rw [modByMonic_eq_zero_iff_dvd (monic_X_pow n)]
      exact pow_dvd_pow X (by omega)
    rw [hz, coeff_zero, ite_eq_right (fun h' => absurd h' (by omega))]

theorem structure_eq (R : Type) [Field R] (n : ℕ) (i j k : Fin n) :
    structureTensor (TruncatedPolynomialAlgebras.basis n R) i j k = if (i : ℕ) + j = k then 1 else 0 := by
  rw [structureTensor_apply, TruncatedPolynomialAlgebras.basis, monicQuotientBasis_apply,
    monicQuotientBasis_apply, ← AdjoinRoot.mk_X, ← map_pow, ← map_pow, ← map_mul, monicQuotientBasis_repr_mk,
    coeff_mod]

def leftZ : Fin 36 → Fin 11 → ZMod 2 := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0],
    ![0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0],
    ![1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0],
    ![1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0],
    ![1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0],
    ![1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0],
    ![1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0],
    ![0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]]
def rightZ : Fin 36 → Fin 11 → ZMod 2 := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0],
    ![0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0],
    ![1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0],
    ![0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0],
    ![1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0],
    ![1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]]
def outZ : Fin 36 → Fin 11 → ZMod 2 := ![![1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0],
    ![0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1],
    ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1],
    ![0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1],
    ![0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1],
    ![0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ i j k : Fin 11, (if (i : ℕ) + j = k then 1 else 0 : ZMod 2) =
    ∑ t, leftZ t i * rightZ t j * outZ t k := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearRank (Catalogue.truncatedPolynomialMultiplication 11 R) ≤ 36 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP R 2 := charP_of_card_eq_prime hcard
  let φ : ZMod 2 →+* R := ZMod.castHom (dvd_refl 2) R
  rw [show OpenTanuki.bilinearRank (Catalogue.truncatedPolynomialMultiplication 11 R) =
      algebraRank R (TruncatedPolynomialAlgebras 11 R) from rfl,
    algebraRank_eq (TruncatedPolynomialAlgebras.basis 11 R)]
  have h : tensorRank (structureTensor (TruncatedPolynomialAlgebras.basis 11 R)) ≤ 36 := tensorRank_le
    { a := fun t i => φ (leftZ t i)
      b := fun t j => φ (rightZ t j)
      c := fun t k => φ (outZ t k)
      coefficients := fun i j k => by
        have h := congrArg φ (decomp i j k)
        simp only [map_sum, map_mul] at h
        rw [structure_eq, ← h]
        split_ifs <;> simp }
  exact h

end TruncatedPolynomialAlgebras.R003506