import Catalogue.Sedenions
import Catalogue.Tests.CayleyDicksonAlgebras

/-! Checks of the sedenion definitions against the records O000011, M000018, M000622, M000623,
M000624, M000625, M000626, M000627, and M003706. The expected values come from the doubling rule
`(a, b)(c, d) := (ac - d̄b, da + bc̄)` of the records, evaluated outside Lean on nested pairs of
integers. The products of basis elements are those of the examples in the records. -/

namespace Catalogue.Tests.Sedenions

open Catalogue OpenTanuki MvPolynomial Module
open Catalogue.Tests.CayleyDicksonAlgebras (eval_squaring inverse_eq norm_ne_zero cd)

variable {R : Type*} [CommRing R]

/-- The basis element `e_i` over `R`. -/
noncomputable abbrev b (i : Fin 16) : Sedenions R := Sedenions.basis R i

/-- The product of two basis elements, `e_i e_j = s e_k` with `k = i ⊕ j` and `s = s_4(i, j)`. -/
theorem b_mul_b (i j k : Fin 16) (s : ℤ) (hk : (i : ℕ) ^^^ j = k) (hs : cdSign 4 i j = s) :
    (b i * b j : Sedenions R) = (s : R) • b k := by
  rw [b, b, Sedenions.basis, CayleyDicksonAlgebras.basis_mul_basis, hs]
  congr

/-! The examples of the records: `e_1 e_2 = e_3`, `e_2 e_1 = -e_3`, and
`(e_1 e_2) e_4 - e_1 (e_2 e_4) = 2 e_7`. -/

example : sedenionMultiplication R (b 1) (b 2) = b 3 := by
  rw [sedenionMultiplication, cayleyDicksonMultiplication, LinearMap.mul_apply', b_mul_b 1 2 3 (1) (by decide) (by decide),
    Int.cast_one, one_smul]

example : sedenionMultiplication R (b 2) (b 1) = -b 3 := by
  rw [sedenionMultiplication, cayleyDicksonMultiplication, LinearMap.mul_apply', b_mul_b 2 1 3 (-1) (by decide) (by decide),
    Int.cast_neg, Int.cast_one, neg_one_smul]

example : sedenionCommutator R (b 1) (b 2) = (2 : R) • b 3 := by
  rw [sedenionCommutator, cayleyDicksonCommutator, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mul_apply', b_mul_b 1 2 3 (1) (by decide) (by decide),
    b_mul_b 2 1 3 (-1) (by decide) (by decide)]
  module

example : sedenionAssociator R (b 1) (b 2) (b 4) = (2 : R) • b 7 := by
  rw [sedenionAssociator, cayleyDicksonAssociator, Hypercomplex.associatorMap_apply,
    b_mul_b 1 2 3 (1) (by decide) (by decide), smul_mul_assoc, b_mul_b 3 4 7 (1) (by decide) (by decide),
    b_mul_b 2 4 6 (1) (by decide) (by decide), mul_smul_comm, b_mul_b 1 6 7 (-1) (by decide) (by decide)]
  module

/-! The zero divisors `(e_1 + e_10)(e_4 - e_15) = 0` of the records. -/

example : (b 1 + b 10) * (b 4 - b 15) = (0 : Sedenions R) := by
  rw [add_mul, mul_sub, mul_sub, b_mul_b 1 4 5 (1) (by decide) (by decide),
    b_mul_b 1 15 14 (-1) (by decide) (by decide), b_mul_b 10 4 14 (-1) (by decide) (by decide),
    b_mul_b 10 15 5 (1) (by decide) (by decide)]
  module

/-! The maps at sample points. -/

/-- A sample element. -/
def x : Sedenions ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3]

/-- A sample element. -/
def y : Sedenions ℤ := ![-3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0]

/-- A sample element. -/
def z : Sedenions ℤ := ![0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1]

/-- The coordinates of `x`. -/
def v : Fin 16 → ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3]

example : (fun k => eval v (sedenionSquaring ℤ k)) = ![-141, 4, 0, -8, -12, 4, -4, -8, -12, -20, -4, -8, -16, -20, -24, -12] := by
  funext k
  exact (eval_squaring 4 v k).trans (by revert k; decide +kernel)

example : (fun k => sedenionMultiplication ℤ x y k) = ![8, -2, 5, -34, -27, 60, -16, -16, -4, -14, 3, 10, -45, -24, 18, 25] := by
  decide +kernel

example : (fun k => sedenionCommutator ℤ x y k) = ![0, -10, 22, -60, -28, 106, -22, -32, 10, 14, 8, 40, -74, -14, 60, 68] := by
  decide +kernel

example : (fun k => sedenionAssociator ℤ x y z k) = ![0, -118, -8, -330, -68, -374, -40, -46, -136, -148, 384, 136, 52, -164, 64, 236] := by
  decide +kernel

example : (fun k => sedenionConjugation ℤ x k) = ![-2, 1, 0, -2, -3, 1, -1, -2, -3, -5, -1, -2, -4, -5, -6, -3] := by
  funext k
  exact (CayleyDicksonAlgebras.conjugation_apply 4 x k).trans (by revert k; decide)

example : eval v (sedenionNorm ℤ 0) = 149 := by
  simp only [sedenionNorm, cayleyDicksonNorm, map_sum, map_pow, eval_X]
  decide

/-! The norm is `x x̄`, and the inverse `N(x)⁻¹ x̄` of the generic element `x` over the rational
functions satisfies `x x⁻¹ = x⁻¹ x = e_0`. -/

example (x : Fin 16 → R) :
    cd 4 x * sedenionConjugation R (cd 4 x) = eval x (sedenionNorm R 0) • Sedenions.basis R 0 := by
  refine (CayleyDicksonAlgebras.mul_conjugation 4 (cd 4 x)).trans (congrArg (· • _) ?_)
  simp only [sedenionNorm, cayleyDicksonNorm, map_sum, map_pow, MvPolynomial.eval_X (f := x)]
  rfl

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cd 4 (vars (2 ^ 4) F) * cd 4 (sedenionInverse F) = Sedenions.basis (RatFun (2 ^ 4) F) 0 := by
  rw [sedenionInverse, inverse_eq, mul_smul_comm, CayleyDicksonAlgebras.mul_conjugation, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis 4 (RatFun (2 ^ 4) F) 0)
    (inv_mul_cancel₀ (norm_ne_zero 4 F))).trans (one_smul _ _)

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cd 4 (sedenionInverse F) * cd 4 (vars (2 ^ 4) F) = Sedenions.basis (RatFun (2 ^ 4) F) 0 := by
  rw [sedenionInverse, inverse_eq, smul_mul_assoc, CayleyDicksonAlgebras.conjugation_mul, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis 4 (RatFun (2 ^ 4) F) 0)
    (inv_mul_cancel₀ (norm_ne_zero 4 F))).trans (one_smul _ _)

/-! The cross product of pure sedenions: `e_1 × e_2 = e_3` and `e_10 × e_15 = e_5` over every
commutative ring, and its value at the imaginary parts of `x` and `y`, which is half the imaginary
part of their commutator above. -/

example : pureSedenionCrossProduct R (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
  rw [pureSedenionCrossProduct, CayleyDicksonAlgebras.crossProduct_single]
  funext k
  rw [Pi.smul_apply, CayleyDicksonAlgebras.imPart_basis]
  fin_cases k <;> simp [cdSign]

example : pureSedenionCrossProduct R (Pi.single 9 1) (Pi.single 14 1) = Pi.single 4 1 := by
  rw [pureSedenionCrossProduct, CayleyDicksonAlgebras.crossProduct_single]
  funext k
  rw [Pi.smul_apply, CayleyDicksonAlgebras.imPart_basis]
  fin_cases k <;> simp [cdSign]

example : pureSedenionCrossProduct ℤ ![-1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3]
    ![0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0] =
    ![-5, 11, -30, -14, 53, -11, -16, 5, 7, 4, 20, -37, -7, 30, 34] := by
  decide +kernel

end Catalogue.Tests.Sedenions
