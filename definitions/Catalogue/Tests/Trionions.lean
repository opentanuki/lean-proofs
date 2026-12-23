import Catalogue.Trionions
import Catalogue.Pentarnions

/-! Checks of the trionion definitions against the records O000014, M000028, M000029, M000030,
M000031, M000032, M000033, and M000034. The expected values come from the product formula of the
record, evaluated outside Lean: the structure constants, the products of the units and the
associators in the record, and the maps at sample points. Squaring is compared with its formula as a
polynomial identity, and the inverse through `x x⁻¹ = x⁻¹ x = 1` for the generic element. -/

namespace Catalogue.Tests.Trionions

open Catalogue OpenTanuki MvPolynomial Module

/-! The structure constants. -/

example : Trionions.tensor ℤ = fun a b c =>
    (![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![-6, 0, 0], ![0, -2, 0]], ![![0, 0, 1], ![0, 2, 0], ![-2, 0, 0]]] :
      Fin 3 → Fin 3 → Fin 3 → ℤ) a b c := by
  decide

/-! Products from the record. -/

/-- The basis element with index `i` over the integers. -/
def e (i : Fin 3) : Trionions ℤ := Pi.single i 1

example : (fun k => (e 1 * e 1 : Trionions ℤ) k) = ![-6, 0, 0] := by
  decide

example : (fun k => (e 2 * e 2 : Trionions ℤ) k) = ![-2, 0, 0] := by
  decide

example : (fun k => (e 1 * e 2 : Trionions ℤ) k) = ![0, -2, 0] := by
  decide

example : (fun k => (e 2 * e 1 : Trionions ℤ) k) = ![0, 2, 0] := by
  decide

example : (fun k => (trionionCommutator ℤ (e 1) (e 2) : Trionions ℤ) k) = ![0, -4, 0] := by
  decide

example : (fun k => (trionionAssociator ℤ (e 1) (e 1) (e 2) : Trionions ℤ) k) = ![-12, 0, -6] := by
  decide

example : (fun k => (e 1 * e 2 * e 1 - e 1 * (e 2 * e 1) : Trionions ℤ) k) = ![24, 0, 0] := by
  decide

/-! The maps at sample points. -/

/-- A sample element. -/
def x : Trionions ℤ := ![2, -1, 3]

/-- A sample element. -/
def y : Trionions ℤ := ![-1, 2, 1]

/-- A sample element. -/
def z : Trionions ℤ := ![1, 3, -2]

example : (fun k => trionionMultiplication ℤ x y k) = ![4, 19, -1] := by decide

example : (fun k => trionionCommutator ℤ x y k) = ![0, 28, 0] := by decide

example : (fun k => trionionAssociator ℤ x y z k) = ![-336, -42, 84] := by decide

example : (fun k => trionionConjugation ℤ x k) = ![2, 1, -3] := by decide

example : eval (![2, -1, 3] : Fin 3 → ℤ) (trionionNorm ℤ 0) = 28 := by
  simp [trionionNorm]

/-! Squaring is the formula `x^2 = (a^2 - 6b^2 - 2c^2) + 2ab U + 2ac V`. -/

example (R : Type*) [CommRing R] : trionionSquaring R = ![X 0 ^ 2 - 6 * X 1 ^ 2 - 2 * X 2 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2] := by
  have hT : bilinearTensor (Trionions.basis R) (Trionions.basis R) (Trionions.basis R)
      (LinearMap.mul R (Trionions R)) = Trionions.tensor R :=
    StructAlg.structureTensor_basis
  funext k
  have h : trionionSquaring R k = ∑ i, ∑ j, C (Trionions.tensor R i j k) * X i * X j := by
    simp only [trionionSquaring, diagonalPolynomial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun c => C c * X i * X j) (congrFun (congrFun (congrFun hT i) j) k)
  rw [h]
  fin_cases k <;>
    simp [Fin.sum_univ_succ, Trionions.tensor, Hypercomplex.tensorOfBilin, Trionions.product,
      Pi.single_apply, map_ofNat] <;>
    ring

/-! The inverse: `x x⁻¹ = x⁻¹ x = 1` for the generic element `x` over the rational functions. -/

open StraightLine.Division (vars RatFun) in
/-- The element with coordinates `v`. -/
def el (F : Type*) [Field F] (v : Fin 3 → RatFun 3 F) : Trionions (RatFun 3 F) := v

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    el F (vars 3 F) * el F (trionionInverse F) = Trionions.identity _ ∧
      el F (trionionInverse F) * el F (vars 3 F) = Trionions.identity _ := by
  set N := (vars 3 F) 0 ^ 2 + 6 * (vars 3 F) 1 ^ 2 + 2 * (vars 3 F) 2 ^ 2 with hNdef
  have hN : N ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + 6 * X 1 ^ 2 + 2 * X 2 ^ 2 : MvPolynomial (Fin 3) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 3) F) (RatFun 3 F)
      simpa [StraightLine.Division.vars, hNdef, map_ofNat] using h
    have := congrArg (eval (Pi.single 0 1)) h'
    simp at this
  have hinv : el F (trionionInverse F) = N⁻¹ • trionionConjugation _ (el F (vars 3 F)) := by
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> exact div_eq_inv_mul _ _
  have hm := Trionions.mul_conjugation (el F (vars 3 F))
  have hc := Trionions.conjugation_mul (el F (vars 3 F))
  change _ = N • _ at hm hc
  constructor
  · rw [hinv, mul_smul_comm, hm, smul_smul, inv_mul_cancel₀ hN, one_smul]
  · rw [hinv, smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-! The trionions are the subalgebra of the pentarnions spanned by `1`, `U = I + J + K`, and
`V = L`: the map `a + bU + cV ↦ a + b(I + J + K) + cL` is multiplicative. -/

example (R : Type*) [CommRing R] (p q : Fin 3 → R) :
    Pentarnions.product R ![p 0, p 1, p 1, p 1, p 2] ![q 0, q 1, q 1, q 1, q 2] =
      let r := Trionions.product R p q
      ![r 0, r 1, r 1, r 1, r 2] := by
  funext k
  fin_cases k <;> simp [Pentarnions.product, Trionions.product] <;> ring

end Catalogue.Tests.Trionions
