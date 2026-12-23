import Catalogue.Pentarnions

/-! Checks of the pentarnion definitions against the records O000013, M000021, M000022, M000023,
M000024, M000025, M000026, and M000027. The expected values come from the product formula of the
record, evaluated outside Lean: the structure constants, the products of the units, associators, and
commutators in the record, and the maps at sample points. Squaring is compared with its formula as a
polynomial identity, and the inverse through `x x⁻¹ = x⁻¹ x = 1` for the generic element. -/

namespace Catalogue.Tests.Pentarnions

open Catalogue OpenTanuki MvPolynomial Module

/-! The structure constants. -/

example : Pentarnions.tensor ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0], ![-2, 0, 0, 0, 0], ![0, 0, 0, 1, 1], ![0, 0, -1, 0, -1], ![0, 0, -1, -1, 0]], ![![0, 0, 1, 0, 0], ![0, 0, 0, -1, -1], ![-2, 0, 0, 0, 0], ![0, 1, 0, 0, 1], ![0, -1, 0, -1, 0]], ![![0, 0, 0, 1, 0], ![0, 0, 1, 0, 1], ![0, -1, 0, 0, -1], ![-2, 0, 0, 0, 0], ![0, -1, -1, 0, 0]], ![![0, 0, 0, 0, 1], ![0, 0, 1, 1, 0], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![-2, 0, 0, 0, 0]]] :
      Fin 5 → Fin 5 → Fin 5 → ℤ) a b c := by
  decide

/-! Products from the record. -/

/-- The basis element with index `i` over the integers. -/
def e (i : Fin 5) : Pentarnions ℤ := Pi.single i 1

example : (fun k => (e 1 * e 2 : Pentarnions ℤ) k) = ![0, 0, 0, 1, 1] := by
  decide

example : (fun k => (e 2 * e 3 : Pentarnions ℤ) k) = ![0, 1, 0, 0, 1] := by
  decide

example : (fun k => (e 3 * e 1 : Pentarnions ℤ) k) = ![0, 0, 1, 0, 1] := by
  decide

example : (fun k => (e 4 * e 1 : Pentarnions ℤ) k) = ![0, 0, 1, 1, 0] := by
  decide

example : (fun k => (e 4 * e 2 : Pentarnions ℤ) k) = ![0, 1, 0, 1, 0] := by
  decide

example : (fun k => (e 4 * e 3 : Pentarnions ℤ) k) = ![0, 1, 1, 0, 0] := by
  decide

example : (fun k => (e 1 * e 1 : Pentarnions ℤ) k) = ![-2, 0, 0, 0, 0] := by
  decide

example : (fun k => (e 2 * e 1 : Pentarnions ℤ) k) = ![0, 0, 0, -1, -1] := by
  decide

example : (fun k => (pentarnionAssociator ℤ (e 1) (e 2) (e 3) : Pentarnions ℤ) k) = ![0, 1, 2, 1, 0] := by
  decide

example : (fun k => (pentarnionAssociator ℤ (e 1) (e 1) (e 2) : Pentarnions ℤ) k) = ![0, 0, 0, 1, 1] := by
  decide

example : (fun k => (pentarnionCommutator ℤ (e 1) (e 2) : Pentarnions ℤ) k) = ![0, 0, 0, 2, 2] := by
  decide

example : (fun k => ((e 1 + e 3) * e 4 * (e 1 + e 3) - (e 1 + e 3) * (e 4 * (e 1 + e 3)) : Pentarnions ℤ) k) = ![8, 0, 0, 0, 0] := by
  decide

/-! The maps at sample points. -/

/-- A sample element. -/
def x : Pentarnions ℤ := ![2, -1, 3, 1, -2]

/-- A sample element. -/
def y : Pentarnions ℤ := ![-1, 2, 1, -3, 1]

/-- A sample element. -/
def z : Pentarnions ℤ := ![1, 3, -2, 2, -1]

example : (fun k => pentarnionMultiplication ℤ x y k) = ![6, -5, 0, -22, -14] := by decide

example : (fun k => pentarnionCommutator ℤ x y k) = ![0, -20, 2, -30, -36] := by decide

example : (fun k => pentarnionAssociator ℤ x y z k) = ![136, -132, -183, -105, -50] := by decide

example : (fun k => pentarnionConjugation ℤ x k) = ![2, 1, -3, -1, 2] := by decide

example : eval (![2, -1, 3, 1, -2] : Fin 5 → ℤ) (pentarnionNorm ℤ 0) = 34 := by
  simp [pentarnionNorm]

/-! Squaring is the formula `x^2 = (a^2 - 2 u ⬝ u) + 2a u`. -/

example (R : Type*) [CommRing R] : pentarnionSquaring R = ![X 0 ^ 2 - 2 * (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2), 2 * X 0 * X 1,
      2 * X 0 * X 2, 2 * X 0 * X 3, 2 * X 0 * X 4] := by
  have hT : bilinearTensor (Pentarnions.basis R) (Pentarnions.basis R) (Pentarnions.basis R)
      (LinearMap.mul R (Pentarnions R)) = Pentarnions.tensor R :=
    StructAlg.structureTensor_basis
  funext k
  have h : pentarnionSquaring R k = ∑ i, ∑ j, C (Pentarnions.tensor R i j k) * X i * X j := by
    simp only [pentarnionSquaring, diagonalPolynomial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun c => C c * X i * X j) (congrFun (congrFun (congrFun hT i) j) k)
  rw [h]
  fin_cases k <;>
    simp [Fin.sum_univ_succ, Pentarnions.tensor, Hypercomplex.tensorOfBilin, Pentarnions.product,
      Pi.single_apply, map_ofNat] <;>
    ring

/-! The inverse: `x x⁻¹ = x⁻¹ x = 1` for the generic element `x` over the rational functions. -/

open StraightLine.Division (vars RatFun) in
/-- The element with coordinates `v`. -/
def el (F : Type*) [Field F] (v : Fin 5 → RatFun 5 F) : Pentarnions (RatFun 5 F) := v

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    el F (vars 5 F) * el F (pentarnionInverse F) = Pentarnions.identity _ ∧
      el F (pentarnionInverse F) * el F (vars 5 F) = Pentarnions.identity _ := by
  set N := (vars 5 F) 0 ^ 2 + 2 * ((vars 5 F) 1 ^ 2 + (vars 5 F) 2 ^ 2 + (vars 5 F) 3 ^ 2 + (vars 5 F) 4 ^ 2) with hNdef
  have hN : N ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + 2 * (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2) : MvPolynomial (Fin 5) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 5) F) (RatFun 5 F)
      simpa [StraightLine.Division.vars, hNdef, map_ofNat] using h
    have := congrArg (eval (Pi.single 0 1)) h'
    simp at this
  have hinv : el F (pentarnionInverse F) = N⁻¹ • pentarnionConjugation _ (el F (vars 5 F)) := by
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> exact div_eq_inv_mul _ _
  have hm := Pentarnions.mul_conjugation (el F (vars 5 F))
  have hc := Pentarnions.conjugation_mul (el F (vars 5 F))
  change _ = N • _ at hm hc
  constructor
  · rw [hinv, mul_smul_comm, hm, smul_smul, inv_mul_cancel₀ hN, one_smul]
  · rw [hinv, smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ hN, one_smul]

end Catalogue.Tests.Pentarnions
