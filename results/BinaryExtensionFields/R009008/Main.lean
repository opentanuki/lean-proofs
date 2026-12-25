import OpenTanuki.Algebra.NaiveBounds
import Catalogue.BinaryExtensionFields

/-! Over the field `K` with two elements, carry-less multiplication of two words of `w`
bits, the product of two polynomials with `w` coefficients, has tensor rank at least `2 w - 1`.
Each of the `2 w - 1` output coordinates `k` is the product `x^i x^j` of two input monomials with
`i + j = k`, so the values of the map contain every standard basis vector of the output, and the
rank is at least the dimension of their span. -/

namespace BinaryExtensionFields.R009008

open OpenTanuki Catalogue Module

/-- Over the field with two elements, carry-less multiplication of two words of `w`
bits has tensor rank at least `2 w - 1`. -/
theorem main (w : ℕ) : 2 * w - 1 ≤ bilinearRank (carryLessMultiplication w) := by
  have hK : ∀ k ∈ (Finset.univ : Finset (Fin (w + w - 1))), ∃ x y,
      carryLessMultiplication w x y = Pi.basisFun (ZMod 2) (Fin (w + w - 1)) k := by
    intro k _
    have hk := k.isLt
    let i : Fin w := ⟨min (k : ℕ) (w - 1), by omega⟩
    let j : Fin w := ⟨(k : ℕ) - min (k : ℕ) (w - 1), by omega⟩
    refine ⟨Pi.single i 1, Pi.single j 1, funext fun o => ?_⟩
    rw [carryLessMultiplication, tensorBilin_apply, Tensor.eval_single, Pi.basisFun_apply,
      Tensor.polyMul]
    rw [Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext (by simp only [i, j] at h1; omega)) h2
    · exact absurd (by rw [h2]; simp only [i, j]; omega) h1
    · rfl
  have h := card_le_bilinearRank_of_basis_values (Pi.basisFun (ZMod 2) (Fin (w + w - 1)))
    (carryLessMultiplication w) Finset.univ hK
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

end BinaryExtensionFields.R009008
