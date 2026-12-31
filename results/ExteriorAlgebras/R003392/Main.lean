import Mathlib.Basic.Complex.Basic
import Catalogue.ExteriorAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.SignedPattern

namespace ExteriorAlgebras.R003392
open OpenTanuki Catalogue

/-- The sign pattern of the exterior product: `e_S e_T = (-1)^N(S, T) e_{S ∪ T}` for disjoint
`S` and `T`. -/
def extSigns (n : ℕ) (a b c : Fin (2 ^ n)) : Option Bool :=
  if (a : ℕ) &&& (b : ℕ) = 0 ∧ (a : ℕ) ||| (b : ℕ) = c then
    some (decide (Odd (Finset.univ.filter fun st : Fin n × Fin n =>
      st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card))
  else none

theorem ext_eq (n : ℕ) : ExteriorAlgebras.tensor n ℂ = Tensor.ofSigns (extSigns n) := by
  funext a b c
  simp only [ExteriorAlgebras.tensor, Tensor.ofSigns, extSigns]
  split_ifs with h
  · generalize (Finset.univ.filter fun st : Fin n × Fin n =>
      st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card = k
    by_cases ho : Odd k
    · simp [ho, ho.neg_one_pow]
    · have he : Even k := Nat.not_odd_iff_even.mp ho
      simp [ho, he.neg_one_pow]
  · rfl

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.ExteriorAlgebras.basis 2 ℂ) (Catalogue.ExteriorAlgebras.basis 2 ℂ) (Catalogue.ExteriorAlgebras.basis 2 ℂ) (Catalogue.exteriorProduct 2 ℂ)) ≤ 14 := by
  rw [Catalogue.exteriorProduct, coordinatePolynomialsIn_mul,
    ExteriorAlgebras.structureTensor_basis, ext_eq]
  exact totalComplexity_ofSigns_le _ (by decide +kernel) _ (by decide +kernel)

end ExteriorAlgebras.R003392