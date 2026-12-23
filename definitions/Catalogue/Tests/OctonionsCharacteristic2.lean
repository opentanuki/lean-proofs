import Catalogue.OctonionsCharacteristic2
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the octonions in characteristic 2 against the records O000005,
M000003, M000600, M000601, M000602, M000603, M000604, and M000605. The expected values come from
Zorn's product of the record, evaluated outside Lean over the field `ZMod 2`: the structure
constants, the products in the justifications of the record, and the maps at sample points. The
inverse is checked through `x x⁻¹ = x⁻¹ x = e_1 + e_2` for the generic element. -/

namespace Catalogue.Tests.OctonionsCharacteristic2

open Catalogue OpenTanuki MvPolynomial Module Matrix


/-! The structure constants over `ZMod 2`, each `0` or `1`. -/

example : OctonionsCharacteristic2.tensor (ZMod 2) = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]] :
      Fin 8 → Fin 8 → Fin 8 → ZMod 2) a b c := by
  decide

/-! Products of basis elements: `e_1 u_1 = u_1`, `u_1 e_1 = 0`, `e_1 e_2 = 0`, `(e_1 u_1) u_2 = v_3`,
and `e_1 (u_1 u_2) = 0`, so that the associator is not zero. -/

/-- The basis element with index `i` over `ZMod 2`. -/
def e (i : Fin 8) : OctonionsCharacteristic2 (ZMod 2) := Pi.single i 1

example : (fun k => octonionMultiplicationCharacteristic2 (ZMod 2) (e 0) (e 1) k) =
    fun k => e 1 k := by decide

example : (fun k => octonionMultiplicationCharacteristic2 (ZMod 2) (e 1) (e 0) k) = 0 := by decide

example : (fun k => octonionMultiplicationCharacteristic2 (ZMod 2) (e 0) (e 7) k) = 0 := by decide

example : (fun k => octonionAssociatorCharacteristic2 (ZMod 2) (e 0) (e 1) (e 2) k) =
    fun k => e 6 k := by decide

/-! The maps at sample points over `ZMod 2`. -/

/-- A sample element. -/
def x : OctonionsCharacteristic2 (ZMod 2) := ![0, 1, 1, 0, 0, 1, 0, 1]

/-- A sample element. -/
def y : OctonionsCharacteristic2 (ZMod 2) := ![1, 0, 0, 1, 1, 0, 0, 1]

/-- A sample element. -/
def z : OctonionsCharacteristic2 (ZMod 2) := ![1, 0, 0, 1, 1, 1, 0, 0]

example : (fun k => octonionMultiplicationCharacteristic2 (ZMod 2) x y k) = ![1, 1, 1, 1, 0, 0, 0, 1] := by
  decide

example : (fun k => octonionCommutatorCharacteristic2 (ZMod 2) x y k) = ![1, 0, 0, 1, 1, 0, 0, 1] := by
  decide

example : (fun k => octonionAssociatorCharacteristic2 (ZMod 2) x y z k) = ![0, 0, 0, 1, 0, 0, 0, 0] := by
  decide

example : (fun k => octonionConjugationCharacteristic2 (ZMod 2) x k) = ![1, 1, 1, 0, 0, 1, 0, 0] := by
  decide

/-- Evaluating the squaring polynomials at `v` gives the coordinates of `vv`, computed from the
structure constants. -/
theorem eval_squaring (v : Fin 8 → ZMod 2) (k : Fin 8) :
    eval v (octonionSquaringCharacteristic2 (ZMod 2) k) =
      (OctonionsCharacteristic2.tensor (ZMod 2)).eval v v k := by
  have hT : bilinearTensor (OctonionsCharacteristic2.basis (ZMod 2))
      (OctonionsCharacteristic2.basis (ZMod 2)) (OctonionsCharacteristic2.basis (ZMod 2))
      (LinearMap.mul (ZMod 2) (OctonionsCharacteristic2 (ZMod 2))) =
      OctonionsCharacteristic2.tensor (ZMod 2) :=
    StructAlg.structureTensor_basis
  simp only [octonionSquaringCharacteristic2, diagonalPolynomial, map_sum, map_mul, eval_C, eval_X,
    Tensor.eval]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * v i * v j) (congrFun (congrFun (congrFun hT i) j) k)

example : (fun k => eval (![0, 1, 1, 0, 0, 1, 0, 1] : Fin 8 → ZMod 2)
    (octonionSquaringCharacteristic2 (ZMod 2) k)) = ![1, 1, 1, 0, 0, 1, 0, 0] := by
  funext k
  exact (eval_squaring _ k).trans (by revert k; decide)

example : eval (![0, 1, 1, 0, 0, 1, 0, 1] : Fin 8 → ZMod 2) (octonionNormCharacteristic2 (ZMod 2) 0) =
    1 := by
  simp only [octonionNormCharacteristic2, map_add, map_mul, eval_X]
  decide

/-! In characteristic 2 the structure constants are those of the split octonions. -/

example (F : Type*) [Field F] [CharP F 2] :
    OctonionsCharacteristic2.tensor F = SplitOctonions.tensor F :=
  OctonionsCharacteristic2.tensor_eq_splitOctonions

/-! The inverse: `x x⁻¹ = x⁻¹ x = e_1 + e_2` for the generic element `x` over the rational
functions, which have characteristic 2. -/

open StraightLine.Division (vars RatFun) in
/-- The rational functions over a field of characteristic 2 have characteristic 2. -/
instance charP_ratFun (F : Type*) [Field F] [CharP F 2] : CharP (RatFun 8 F) 2 :=
  charP_of_injective_algebraMap (algebraMap F _).injective 2

open StraightLine.Division (vars RatFun) in
/-- The element with coordinates `v`. -/
def oc (F : Type*) [Field F] [CharP F 2] (v : Fin 8 → RatFun 8 F) :
    OctonionsCharacteristic2 (RatFun 8 F) := v

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] [CharP F 2] :
    oc F (vars 8 F) * oc F (octonionInverseCharacteristic2 F) =
        OctonionsCharacteristic2.identity _ ∧
      oc F (octonionInverseCharacteristic2 F) * oc F (vars 8 F) =
        OctonionsCharacteristic2.identity _ := by
  set N := vars 8 F 0 * vars 8 F 7 + vars 8 F 1 * vars 8 F 4 + vars 8 F 2 * vars 8 F 5 +
      vars 8 F 3 * vars 8 F 6 with hNdef
  have hN : N ≠ 0 := by
    intro h
    have h' : (X 0 * X 7 + X 1 * X 4 + X 2 * X 5 + X 3 * X 6 : MvPolynomial (Fin 8) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 8) F) (RatFun 8 F)
      simpa [StraightLine.Division.vars, hNdef] using h
    have := congrArg (eval ![1, 0, 0, 0, 0, 0, 0, 1]) h'
    simp at this
  have hinv : oc F (octonionInverseCharacteristic2 F) =
      N⁻¹ • octonionConjugationCharacteristic2 _ (oc F (vars 8 F)) :=
    StructAlg.ext fun k => div_eq_inv_mul _ _
  have hm := OctonionsCharacteristic2.mul_conjugation (oc F (vars 8 F))
  have hc := OctonionsCharacteristic2.conjugation_mul (oc F (vars 8 F))
  change _ = N • _ at hm hc
  constructor
  · rw [hinv, mul_smul_comm, hm, smul_smul, inv_mul_cancel₀ hN, one_smul]
  · rw [hinv, smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ hN, one_smul]

end Catalogue.Tests.OctonionsCharacteristic2
