import Catalogue.Octonions
import Catalogue.Tests.CayleyDicksonAlgebras

/-! Checks of the octonion definitions against the records O000010, M000017, M000616, M000617,
M000618, M000619, M000620, M000621, and M003705. The expected values come from the doubling rule
`(a, b)(c, d) := (ac - d̄b, da + bc̄)` of the records, evaluated outside Lean on nested pairs of
integers. The structure constants are checked in full, and the products of basis elements of the
examples in the records. -/

namespace Catalogue.Tests.Octonions

open Catalogue OpenTanuki MvPolynomial Module
open Catalogue.Tests.CayleyDicksonAlgebras (eval_squaring inverse_eq norm_ne_zero cd)

variable {R : Type*} [CommRing R]

/-- The basis element `e_i` over `R`. -/
noncomputable abbrev b (i : Fin 8) : Octonions R := Octonions.basis R i

/-- The product of two basis elements, `e_i e_j = s e_k` with `k = i ⊕ j` and `s = s_3(i, j)`. -/
theorem b_mul_b (i j k : Fin 8) (s : ℤ) (hk : (i : ℕ) ^^^ j = k) (hs : cdSign 3 i j = s) :
    (b i * b j : Octonions R) = (s : R) • b k := by
  rw [b, b, Octonions.basis, CayleyDicksonAlgebras.basis_mul_basis, hs]
  congr

/-! The structure constants in the basis `e_0, …, e_7`. -/

example : structureTensor (Octonions.basis ℤ) = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0]]] :
      Fin 8 → Fin 8 → Fin 8 → ℤ) a b c :=
  StructAlg.structureTensor_basis.trans (by decide)

/-! The examples of the records: `e_1 e_2 = e_3`, `e_2 e_1 = -e_3`, and
`(e_1 e_2) e_4 - e_1 (e_2 e_4) = 2 e_7`. -/

example : octonionMultiplication R (b 1) (b 2) = b 3 := by
  rw [octonionMultiplication, cayleyDicksonMultiplication, LinearMap.mul_apply', b_mul_b 1 2 3 (1) (by decide) (by decide),
    Int.cast_one, one_smul]

example : octonionMultiplication R (b 2) (b 1) = -b 3 := by
  rw [octonionMultiplication, cayleyDicksonMultiplication, LinearMap.mul_apply', b_mul_b 2 1 3 (-1) (by decide) (by decide),
    Int.cast_neg, Int.cast_one, neg_one_smul]

example : octonionCommutator R (b 1) (b 2) = (2 : R) • b 3 := by
  rw [octonionCommutator, cayleyDicksonCommutator, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mul_apply', b_mul_b 1 2 3 (1) (by decide) (by decide),
    b_mul_b 2 1 3 (-1) (by decide) (by decide)]
  module

example : octonionAssociator R (b 1) (b 2) (b 4) = (2 : R) • b 7 := by
  rw [octonionAssociator, cayleyDicksonAssociator, Hypercomplex.associatorMap_apply,
    b_mul_b 1 2 3 (1) (by decide) (by decide), smul_mul_assoc, b_mul_b 3 4 7 (1) (by decide) (by decide),
    b_mul_b 2 4 6 (1) (by decide) (by decide), mul_smul_comm, b_mul_b 1 6 7 (-1) (by decide) (by decide)]
  module

/-! The maps at sample points. -/

/-- A sample element. -/
def x : Octonions ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2]

/-- A sample element. -/
def y : Octonions ℤ := ![-3, 0, 3, -1, 2, -2, 1, -3]

/-- A sample element. -/
def z : Octonions ℤ := ![0, 1, 2, -1, 0, 1, 2, -1]

/-- The coordinates of `x`. -/
def v : Fin 8 → ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2]

example : (fun k => eval v (octonionSquaring ℤ k)) = ![-16, 4, 0, -8, -12, 4, -4, -8] := by
  funext k
  exact (eval_squaring 3 v k).trans (by revert k; decide)

example : (fun k => octonionMultiplication ℤ x y k) = ![5, -2, 1, -21, -8, 14, -6, 11] := by
  decide

example : (fun k => octonionCommutator ℤ x y k) = ![0, -10, 14, -34, 10, 14, -2, 22] := by
  decide

example : (fun k => octonionAssociator ℤ x y z k) = ![0, 86, -36, -42, 12, -58, 16, 30] := by
  decide

example : (fun k => octonionConjugation ℤ x k) = ![-2, 1, 0, -2, -3, 1, -1, -2] := by
  funext k
  exact (CayleyDicksonAlgebras.conjugation_apply 3 x k).trans (by revert k; decide)

example : eval v (octonionNorm ℤ 0) = 24 := by
  simp only [octonionNorm, cayleyDicksonNorm, map_sum, map_pow, eval_X]
  decide

/-! The norm is `x x̄`, and the inverse `N(x)⁻¹ x̄` of the generic element `x` over the rational
functions satisfies `x x⁻¹ = x⁻¹ x = e_0`. -/

example (x : Fin 8 → R) :
    cd 3 x * octonionConjugation R (cd 3 x) = eval x (octonionNorm R 0) • Octonions.basis R 0 := by
  refine (CayleyDicksonAlgebras.mul_conjugation 3 (cd 3 x)).trans (congrArg (· • _) ?_)
  simp only [octonionNorm, cayleyDicksonNorm, map_sum, map_pow, MvPolynomial.eval_X (f := x)]
  rfl

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cd 3 (vars (2 ^ 3) F) * cd 3 (octonionInverse F) = Octonions.basis (RatFun (2 ^ 3) F) 0 := by
  rw [octonionInverse, inverse_eq, mul_smul_comm, CayleyDicksonAlgebras.mul_conjugation, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis 3 (RatFun (2 ^ 3) F) 0)
    (inv_mul_cancel₀ (norm_ne_zero 3 F))).trans (one_smul _ _)

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cd 3 (octonionInverse F) * cd 3 (vars (2 ^ 3) F) = Octonions.basis (RatFun (2 ^ 3) F) 0 := by
  rw [octonionInverse, inverse_eq, smul_mul_assoc, CayleyDicksonAlgebras.conjugation_mul, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis 3 (RatFun (2 ^ 3) F) 0)
    (inv_mul_cancel₀ (norm_ne_zero 3 F))).trans (one_smul _ _)

/-! The cross product of pure octonions: `e_1 × e_2 = e_3` and `e_1 × e_1 = 0` over every
commutative ring, and its value at the imaginary parts of `x` and `y`, which is half the imaginary
part of their commutator above. -/

example : pureOctonionCrossProduct R (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
  rw [pureOctonionCrossProduct, CayleyDicksonAlgebras.crossProduct_single]
  funext k
  rw [Pi.smul_apply, CayleyDicksonAlgebras.imPart_basis]
  fin_cases k <;> simp [cdSign]

example : pureOctonionCrossProduct R (Pi.single 0 1) (Pi.single 0 1) = 0 := by
  rw [pureOctonionCrossProduct]
  exact CayleyDicksonAlgebras.crossProduct_single_self 3 (0 : Fin 7)

example : pureOctonionCrossProduct ℤ ![-1, 0, 2, 3, -1, 1, 2] ![0, 3, -1, 2, -2, 1, -3] =
    ![-5, 7, -17, 5, 7, -1, 11] := by
  decide

end Catalogue.Tests.Octonions
