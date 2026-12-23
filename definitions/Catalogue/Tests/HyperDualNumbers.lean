import Catalogue.HyperDualNumbers

/-! Checks of the hyper-dual definitions against the records O000309, M001042, M001043, and
M001044. The expected values come from the product formula of the record, evaluated outside Lean:
the structure constants in the basis `1, ε₁, ε₂, ε₁ε₂`, a product at a sample point, the formula
of the square, and `a a⁻¹ = 1` for the generic element. -/

namespace Catalogue.Tests.HyperDualNumbers

open Catalogue OpenTanuki MvPolynomial Module

/-! The structure constants, with `ε₁^2 = ε₂^2 = 0`. -/

example : HyperDualNumbers.tensor ℤ = fun a b c =>
    (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℤ) a b c := by
  decide

/-! The element `1` is the identity at a sample point, and a product at sample points. -/

/-- A sample element. -/
def x : HyperDualNumbers ℤ := ![2, -1, 3, 1]

example : (fun k => (HyperDualNumbers.identity ℤ * x) k) = ![2, -1, 3, 1] := by
  decide

/-- A sample element. -/
def y : HyperDualNumbers ℤ := ![1, 2, -1, 4]

example : (fun k => hyperDualMultiplication ℤ x y k) = ![2, 3, 1, 16] := by
  decide

/-! Squaring is `a₀^2 + 2a₀a₁ε₁ + 2a₀a₂ε₂ + 2(a₀a₃ + a₁a₂)ε₁ε₂`. -/

example (R : Type*) [CommRing R] : hyperDualSquaring R =
    ![X 0 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2, 2 * (X 0 * X 3 + X 1 * X 2)] := by
  have hT : bilinearTensor (HyperDualNumbers.basis R) (HyperDualNumbers.basis R)
      (HyperDualNumbers.basis R) (LinearMap.mul R (HyperDualNumbers R)) =
      HyperDualNumbers.tensor R :=
    StructAlg.structureTensor_basis
  funext k
  have h : hyperDualSquaring R k =
      ∑ i, ∑ j, C (HyperDualNumbers.tensor R i j k) * X i * X j := by
    simp only [hyperDualSquaring, diagonalPolynomial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun c => C c * X i * X j) (congrFun (congrFun (congrFun hT i) j) k)
  rw [h]
  fin_cases k <;>
    simp [Fin.sum_univ_four, HyperDualNumbers.tensor, Hypercomplex.tensorOfBilin,
      HyperDualNumbers.product, Pi.single_apply] <;>
    ring

/-! The inverse: `a a⁻¹ = 1` for the generic element over the rational functions. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    HyperDualNumbers.product (RatFun 4 F) (vars 4 F) (hyperDualInverse F) = ![1, 0, 0, 0] := by
  have h0 : vars 4 F 0 ≠ 0 := by
    intro h
    simp [StraightLine.Division.vars] at h
  funext k
  fin_cases k <;> simp [HyperDualNumbers.product, hyperDualInverse] <;> field_simp <;> ring

end Catalogue.Tests.HyperDualNumbers
