import Catalogue.HyperbolicQuaternions

/-! Checks of the hyperbolic quaternion definitions against the records O000313, M001065, M001066,
M001067, M001068, and M001069. The expected values come from the product formula of the record,
evaluated outside Lean: the structure constants, the products of the units and the associator
`(ij)j - i(jj) = -2i` in the record, another associator, and the maps at sample points. Squaring is
compared with its formula as a polynomial identity, and the inverse through `x x⁻¹ = x⁻¹ x = 1` for
the generic element. -/

namespace Catalogue.Tests.HyperbolicQuaternions

open Catalogue OpenTanuki MvPolynomial Module

/-! The structure constants. -/

example : HyperbolicQuaternions.tensor ℤ = fun a b c =>
    (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℤ) a b c := by
  decide

/-! Products from the record. -/

/-- The basis element with index `i` over the integers. -/
def e (i : Fin 4) : HyperbolicQuaternions ℤ := Pi.single i 1

example : (fun k => (e 1 * e 2 : HyperbolicQuaternions ℤ) k) = ![0, 0, 0, 1] := by
  decide

example : (fun k => (e 2 * e 1 : HyperbolicQuaternions ℤ) k) = ![0, 0, 0, -1] := by
  decide

example : (fun k => (e 2 * e 3 : HyperbolicQuaternions ℤ) k) = ![0, 1, 0, 0] := by
  decide

example : (fun k => (e 3 * e 2 : HyperbolicQuaternions ℤ) k) = ![0, -1, 0, 0] := by
  decide

example : (fun k => (e 3 * e 1 : HyperbolicQuaternions ℤ) k) = ![0, 0, 1, 0] := by
  decide

example : (fun k => (e 1 * e 3 : HyperbolicQuaternions ℤ) k) = ![0, 0, -1, 0] := by
  decide

example : (fun k => (e 1 * e 1 : HyperbolicQuaternions ℤ) k) = ![1, 0, 0, 0] := by
  decide

example : (fun k => (e 2 * e 2 : HyperbolicQuaternions ℤ) k) = ![1, 0, 0, 0] := by
  decide

example : (fun k => (e 3 * e 3 : HyperbolicQuaternions ℤ) k) = ![1, 0, 0, 0] := by
  decide

example : (fun k => (e 1 * e 1 * e 2 - e 1 * (e 1 * e 2) : HyperbolicQuaternions ℤ) k) = ![0, 0, 2, 0] := by
  decide

example : (fun k => (e 1 * e 2 * e 2 - e 1 * (e 2 * e 2) : HyperbolicQuaternions ℤ) k) = ![0, -2, 0, 0] := by
  decide

/-! The maps at sample points. -/

/-- A sample element. -/
def x : HyperbolicQuaternions ℤ := ![2, -1, 3, 1]

/-- A sample element. -/
def y : HyperbolicQuaternions ℤ := ![-1, 2, 1, -3]

/-- A sample element. -/
def z : HyperbolicQuaternions ℤ := ![1, 3, -2, 2]

example : (fun k => hyperbolicQuaternionMultiplication ℤ x y k) = ![-4, -5, -2, -14] := by decide

example : (fun k => hyperbolicQuaternionConjugation ℤ x k) = ![2, 1, -3, -1] := by decide

example : eval (![2, -1, 3, 1] : Fin 4 → ℤ) (hyperbolicQuaternionNorm ℤ 0) = -7 := by
  simp [hyperbolicQuaternionNorm]

/-! Squaring is the formula `x^2 = (a^2 + b^2 + c^2 + d^2) + 2ab i + 2ac j + 2ad k`. -/

example (R : Type*) [CommRing R] : hyperbolicQuaternionSquaring R = ![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2,
      2 * X 0 * X 3] := by
  have hT : bilinearTensor (HyperbolicQuaternions.basis R) (HyperbolicQuaternions.basis R) (HyperbolicQuaternions.basis R)
      (LinearMap.mul R (HyperbolicQuaternions R)) = HyperbolicQuaternions.tensor R :=
    StructAlg.structureTensor_basis
  funext k
  have h : hyperbolicQuaternionSquaring R k = ∑ i, ∑ j, C (HyperbolicQuaternions.tensor R i j k) * X i * X j := by
    simp only [hyperbolicQuaternionSquaring, diagonalPolynomial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun c => C c * X i * X j) (congrFun (congrFun (congrFun hT i) j) k)
  rw [h]
  fin_cases k <;>
    simp [Fin.sum_univ_succ, HyperbolicQuaternions.tensor, Hypercomplex.tensorOfBilin, HyperbolicQuaternions.product,
      Pi.single_apply, cross_apply, dotProduct] <;>
    ring

/-! The inverse: `x x⁻¹ = x⁻¹ x = 1` for the generic element `x` over the rational functions. -/

open StraightLine.Division (vars RatFun) in
/-- The element with coordinates `v`. -/
def el (F : Type*) [Field F] (v : Fin 4 → RatFun 4 F) : HyperbolicQuaternions (RatFun 4 F) := v

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    el F (vars 4 F) * el F (hyperbolicQuaternionInverse F) = HyperbolicQuaternions.identity _ ∧
      el F (hyperbolicQuaternionInverse F) * el F (vars 4 F) = HyperbolicQuaternions.identity _ := by
  set N := (vars 4 F) 0 ^ 2 - (vars 4 F) 1 ^ 2 - (vars 4 F) 2 ^ 2 - (vars 4 F) 3 ^ 2 with hNdef
  have hN : N ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2 : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars, hNdef] using h
    have := congrArg (eval (Pi.single 0 1)) h'
    simp at this
  have hinv : el F (hyperbolicQuaternionInverse F) = N⁻¹ • hyperbolicQuaternionConjugation _ (el F (vars 4 F)) := by
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> exact div_eq_inv_mul _ _
  have hm := HyperbolicQuaternions.mul_conjugation (el F (vars 4 F))
  have hc := HyperbolicQuaternions.conjugation_mul (el F (vars 4 F))
  change _ = N • _ at hm hc
  constructor
  · rw [hinv, mul_smul_comm, hm, smul_smul, inv_mul_cancel₀ hN, one_smul]
  · rw [hinv, smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ hN, one_smul]

end Catalogue.Tests.HyperbolicQuaternions
