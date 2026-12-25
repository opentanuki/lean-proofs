import Catalogue.Trigintaduonions
import Catalogue.Tests.CayleyDicksonAlgebras

/-! Checks of the trigintaduonion definitions against the records O000012, M000019, M000628,
M000629, M000630, M000631, M000632, M000633, and M003707. The expected values come from the doubling rule
`(a, b)(c, d) := (ac - d̄b, da + bc̄)` of the records, evaluated outside Lean on nested pairs of
integers. The products of basis elements are those of the examples in the records and associators of
basis elements with indices at least `16`, and the coordinates checked at sample points include
`21`, whose products have one index at least `16`. -/

namespace Catalogue.Tests.Trigintaduonions

open Catalogue OpenTanuki MvPolynomial Module
open Catalogue.Tests.CayleyDicksonAlgebras (eval_squaring inverse_eq norm_ne_zero cd)

variable {R : Type*} [CommRing R]

/-- The basis element `e_i` over `R`. -/
noncomputable abbrev b (i : Fin 32) : Trigintaduonions R := Trigintaduonions.basis R i

/-- The product of two basis elements, `e_i e_j = s e_k` with `k = i ⊕ j` and `s = s_5(i, j)`. -/
theorem b_mul_b (i j k : Fin 32) (s : ℤ) (hk : (i : ℕ) ^^^ j = k) (hs : cdSign 5 i j = s) :
    (b i * b j : Trigintaduonions R) = (s : R) • b k := by
  rw [b, b, Trigintaduonions.basis, CayleyDicksonAlgebras.basis_mul_basis, hs]
  congr

/-! The examples of the records: `e_1 e_2 = e_3`, `e_2 e_1 = -e_3`, and
`(e_1 e_2) e_4 - e_1 (e_2 e_4) = 2 e_7`. -/

example : trigintaduonionMultiplication R (b 1) (b 2) = b 3 := by
  rw [trigintaduonionMultiplication, cayleyDicksonMultiplication, LinearMap.mul_apply', b_mul_b 1 2 3 (1) (by decide) (by decide),
    Int.cast_one, one_smul]

example : trigintaduonionMultiplication R (b 2) (b 1) = -b 3 := by
  rw [trigintaduonionMultiplication, cayleyDicksonMultiplication, LinearMap.mul_apply', b_mul_b 2 1 3 (-1) (by decide) (by decide),
    Int.cast_neg, Int.cast_one, neg_one_smul]

example : trigintaduonionCommutator R (b 1) (b 2) = (2 : R) • b 3 := by
  rw [trigintaduonionCommutator, cayleyDicksonCommutator, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mul_apply', b_mul_b 1 2 3 (1) (by decide) (by decide),
    b_mul_b 2 1 3 (-1) (by decide) (by decide)]
  module

example : trigintaduonionAssociator R (b 1) (b 2) (b 4) = (2 : R) • b 7 := by
  rw [trigintaduonionAssociator, cayleyDicksonAssociator, Hypercomplex.associatorMap_apply,
    b_mul_b 1 2 3 (1) (by decide) (by decide), smul_mul_assoc, b_mul_b 3 4 7 (1) (by decide) (by decide),
    b_mul_b 2 4 6 (1) (by decide) (by decide), mul_smul_comm, b_mul_b 1 6 7 (-1) (by decide) (by decide)]
  module

/-! Associators of basis elements with indices at least `16`, whose signs come from the last
doubling: `(e_16 e_1) e_2 - e_16 (e_1 e_2) = 2 e_19` and `(e_31 e_16) e_1 - e_31 (e_16 e_1) = -2 e_14`,
computed outside Lean from the doubling rule. -/

example : trigintaduonionAssociator R (b 16) (b 1) (b 2) = (2 : R) • b 19 := by
  rw [trigintaduonionAssociator, cayleyDicksonAssociator, Hypercomplex.associatorMap_apply,
    b_mul_b 16 1 17 (-1) (by decide) (by decide), smul_mul_assoc,
    b_mul_b 17 2 19 (-1) (by decide) (by decide), b_mul_b 1 2 3 (1) (by decide) (by decide),
    mul_smul_comm, b_mul_b 16 3 19 (-1) (by decide) (by decide)]
  module

example : trigintaduonionAssociator R (b 31) (b 16) (b 1) = (-2 : R) • b 14 := by
  rw [trigintaduonionAssociator, cayleyDicksonAssociator, Hypercomplex.associatorMap_apply,
    b_mul_b 31 16 15 (-1) (by decide) (by decide), smul_mul_assoc,
    b_mul_b 15 1 14 (1) (by decide) (by decide), b_mul_b 16 1 17 (-1) (by decide) (by decide),
    mul_smul_comm, b_mul_b 31 17 14 (-1) (by decide) (by decide)]
  module

/-! The zero divisors `(e_1 + e_10)(e_4 - e_15) = 0` of the records. -/

example : (b 1 + b 10) * (b 4 - b 15) = (0 : Trigintaduonions R) := by
  rw [add_mul, mul_sub, mul_sub, b_mul_b 1 4 5 (1) (by decide) (by decide),
    b_mul_b 1 15 14 (-1) (by decide) (by decide), b_mul_b 10 4 14 (-1) (by decide) (by decide),
    b_mul_b 10 15 5 (1) (by decide) (by decide)]
  module

/-! The maps at sample points. -/

/-- A sample element. -/
def x : Trigintaduonions ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3, 4, 5, 7, 8, 4, 6, 7, 8, 10, 6, 7, 9, 10, 11, 8, 9]

/-- A sample element. -/
def y : Trigintaduonions ℤ := ![-3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1]

/-- A sample element. -/
def z : Trigintaduonions ℤ := ![0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1]

/-- The coordinates of `x`. -/
def v : Fin 32 → ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3, 4, 5, 7, 8, 4, 6, 7, 8, 10, 6, 7, 9, 10, 11, 8, 9]

example : eval v (trigintaduonionSquaring ℤ 0) = -1092 :=
  (eval_squaring 5 v 0).trans (by decide +kernel)

example : trigintaduonionMultiplication ℤ x y 0 = 11 := by
  decide +kernel

example : trigintaduonionCommutator ℤ x y 0 = 0 := by
  decide +kernel

example : eval v (trigintaduonionSquaring ℤ 7) = -8 :=
  (eval_squaring 5 v 7).trans (by decide +kernel)

example : trigintaduonionMultiplication ℤ x y 7 = -20 := by
  decide +kernel

example : trigintaduonionCommutator ℤ x y 7 = -40 := by
  decide +kernel

example : eval v (trigintaduonionSquaring ℤ 29) = -44 :=
  (eval_squaring 5 v 29).trans (by decide +kernel)

example : trigintaduonionMultiplication ℤ x y 29 = -21 := by
  decide +kernel

example : trigintaduonionCommutator ℤ x y 29 = 24 := by
  decide +kernel

/-! Coordinate `21`, which collects products `e_i e_j` with one index at least `16`, whose signs
come from the last doubling. -/

example : eval v (trigintaduonionSquaring ℤ 21) = -24 :=
  (eval_squaring 5 v 21).trans (by decide +kernel)

example : trigintaduonionMultiplication ℤ x y 21 = -222 := by
  decide +kernel

example : trigintaduonionCommutator ℤ x y 21 = -420 := by
  decide +kernel

example : (fun k => trigintaduonionConjugation ℤ x k) = ![-2, 1, 0, -2, -3, 1, -1, -2, -3, -5, -1, -2, -4, -5, -6, -3, -4, -5, -7, -8, -4, -6, -7, -8, -10, -6, -7, -9, -10, -11, -8, -9] := by
  funext k
  exact (CayleyDicksonAlgebras.conjugation_apply 5 x k).trans (by revert k; decide)

example : eval v (trigintaduonionNorm ℤ 0) = 1100 := by
  simp only [trigintaduonionNorm, cayleyDicksonNorm, map_sum, map_pow, eval_X]
  decide

/-! The norm is `x x̄`, and the inverse `N(x)⁻¹ x̄` of the generic element `x` over the rational
functions satisfies `x x⁻¹ = x⁻¹ x = e_0`. -/

example (x : Fin 32 → R) :
    cd 5 x * trigintaduonionConjugation R (cd 5 x) = eval x (trigintaduonionNorm R 0) • Trigintaduonions.basis R 0 := by
  refine (CayleyDicksonAlgebras.mul_conjugation 5 (cd 5 x)).trans (congrArg (· • _) ?_)
  simp only [trigintaduonionNorm, cayleyDicksonNorm, map_sum, map_pow, MvPolynomial.eval_X (f := x)]
  rfl

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cd 5 (vars (2 ^ 5) F) * cd 5 (trigintaduonionInverse F) = Trigintaduonions.basis (RatFun (2 ^ 5) F) 0 := by
  rw [trigintaduonionInverse, inverse_eq, mul_smul_comm, CayleyDicksonAlgebras.mul_conjugation, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis 5 (RatFun (2 ^ 5) F) 0)
    (inv_mul_cancel₀ (norm_ne_zero 5 F))).trans (one_smul _ _)

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cd 5 (trigintaduonionInverse F) * cd 5 (vars (2 ^ 5) F) = Trigintaduonions.basis (RatFun (2 ^ 5) F) 0 := by
  rw [trigintaduonionInverse, inverse_eq, smul_mul_assoc, CayleyDicksonAlgebras.conjugation_mul, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis 5 (RatFun (2 ^ 5) F) 0)
    (inv_mul_cancel₀ (norm_ne_zero 5 F))).trans (one_smul _ _)

/-! The cross product of pure trigintaduonions: `e_1 × e_2 = e_3` and `e_16 × e_1 = -e_17` over
every commutative ring, and coordinates of its value at the imaginary parts of `x` and `y`, which
are half the coordinates of the commutator above, at `e_7`, `e_21`, and `e_29`. -/

example : pureTrigintaduonionCrossProduct R (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
  rw [pureTrigintaduonionCrossProduct, CayleyDicksonAlgebras.crossProduct_single]
  funext k
  rw [Pi.smul_apply, CayleyDicksonAlgebras.imPart_basis]
  fin_cases k <;> simp [cdSign]

example : pureTrigintaduonionCrossProduct R (Pi.single 15 1) (Pi.single 0 1) = -Pi.single 16 1 := by
  rw [pureTrigintaduonionCrossProduct, CayleyDicksonAlgebras.crossProduct_single]
  funext k
  rw [Pi.smul_apply, CayleyDicksonAlgebras.imPart_basis]
  fin_cases k <;> simp [cdSign]

/-- The imaginary part of `x`. -/
def u : Fin 31 → ℤ := ![-1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3, 4, 5, 7, 8, 4, 6, 7, 8, 10, 6, 7, 9, 10, 11, 8, 9]

/-- The imaginary part of `y`. -/
def w : Fin 31 → ℤ := ![0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1]

example : pureTrigintaduonionCrossProduct ℤ u w 6 = -20 := by
  decide +kernel

example : pureTrigintaduonionCrossProduct ℤ u w 20 = -210 := by
  decide +kernel

example : pureTrigintaduonionCrossProduct ℤ u w 28 = 12 := by
  decide +kernel

end Catalogue.Tests.Trigintaduonions
