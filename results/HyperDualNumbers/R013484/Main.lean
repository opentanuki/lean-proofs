import Catalogue.HyperDualNumbers
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Complexity.StraightLine
import OpenTanuki.Catalogue.ProgramBuilder

/-! The square of the hyper-dual number `a_0 + a_1 ε₁ + a_2 ε₂ + a_3 ε₁ε₂` is
`a_0^2 + 2 a_0 a_1 ε₁ + 2 a_0 a_2 ε₂ + 2 (a_0 a_3 + a_1 a_2) ε₁ε₂`. In characteristic `2` only
`a_0^2` remains, and a program computes the square with one product and one subtraction that
produces `0`. -/

namespace HyperDualNumbers.R013484
open OpenTanuki Catalogue MvPolynomial StraightLine

/-- The structure constants of the hyper-dual numbers in the basis `1, ε₁, ε₂, ε₁ε₂`. -/
def hdTable : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- The hyper-dual structure tensor is the cast of its table. -/
theorem hd_eq (R : Type) [CommRing R] :
    HyperDualNumbers.tensor R = fun i j k => ((hdTable i j k : ℤ) : R) := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [HyperDualNumbers.tensor, Hypercomplex.tensorOfBilin, HyperDualNumbers.product, hdTable]

/-- In characteristic `2` the square of a hyper-dual number is `a_0^2`. -/
theorem squaring_eq (R : Type) [CommRing R] [CharP R 2] :
    hyperDualSquaring R = ![X 0 * X 0, 0, 0, 0] := by
  have h2 : (2 : MvPolynomial (Fin 4) R) = 0 := by
    rw [← map_ofNat C 2, CharTwo.two_eq_zero, map_zero]
  funext k
  simp only [hyperDualSquaring, diagonalPolynomial]
  rw [show bilinearTensor (HyperDualNumbers.basis R) (HyperDualNumbers.basis R)
      (HyperDualNumbers.basis R) (LinearMap.mul R (HyperDualNumbers R)) =
      HyperDualNumbers.tensor R from StructAlg.structureTensor_basis, hd_eq]
  fin_cases k
  · simp [Fin.sum_univ_succ, hdTable]
  · simp [Fin.sum_univ_succ, hdTable]
    linear_combination (X 0 * X 1) * h2
  · simp [Fin.sum_univ_succ, hdTable]
    linear_combination (X 0 * X 2) * h2
  · simp [Fin.sum_univ_succ, hdTable]
    linear_combination (X 0 * X 3 + X 1 * X 2) * h2

theorem main (R : Type) [Field R] [CharP R 2] :
    OpenTanuki.StraightLine.totalComplexity (Catalogue.hyperDualSquaring R) ≤ 5 := by
  rw [squaring_eq]
  have h0 := Reaches.inputs (F := R) (n := 4) Costs.total
  have h1 := h0.mul (f := X 0) (g := X 0) (by simp) (by simp)
  have h2 := h1.sub (f := X 0) (g := X 0) (by simp) (by simp)
  refine Nat.sInf_le (h2.computableWithin fun k => ?_) |>.trans (by decide)
  fin_cases k <;> simp

end HyperDualNumbers.R013484