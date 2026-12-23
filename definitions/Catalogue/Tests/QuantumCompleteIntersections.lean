import Catalogue.QuantumCompleteIntersections
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the quantum complete intersection definitions against the records O000122, M000322,
M000681, and M000682. The table of structure constants for `n = 3` and `q = 3` over `ZMod 7`
was computed outside Lean by normal-ordering the words `x^i y^j x^k y^l` with `yx = qxy` and
`x^3 = y^3 = 0`; the squares for `n = 2` were computed the same way with `q` a variable, and the
commutator `[y, x] = (q - 1) xy` follows from `yx = qxy`. -/

namespace Catalogue.Tests.QuantumCompleteIntersections

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-! The structure constants for `n = 3` and `q = 3` over `ZMod 7`. -/

example : ∀ a b c : Fin 9, QuantumCompleteIntersections.tensor 3 (ZMod 7) 3 a b c =
    (![![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 9 → Fin 9 → Fin 9 → ZMod 7) a b c := by
  decide

/-! The identity is `x^0 y^0`, with index `0`. -/

example (K : Type*) [Field K] (q : K) :
    (1 : QuantumCompleteIntersections 3 K q) = QuantumCompleteIntersections.basis 3 K q 0 := by
  refine StructAlg.ext fun k => ?_
  rw [QuantumCompleteIntersections.basis, StructAlg.basis_apply]
  fin_cases k <;> rfl

/-! Over any field, `y · x = q xy`: the product of the basis elements with indices `1` (`y`) and
`2` (`x`) for `n = 2` is `q` times the basis element with index `3` (`xy`). -/

example (K : Type*) [Field K] (q : K) :
    QuantumCompleteIntersections.basis 2 K q 1 * QuantumCompleteIntersections.basis 2 K q 2 =
      q • QuantumCompleteIntersections.basis 2 K q 3 := by
  refine StructAlg.ext fun k => ?_
  rw [QuantumCompleteIntersections.basis, StructAlg.basis_mul_basis_apply, StructAlg.smul_apply,
    StructAlg.basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [QuantumCompleteIntersections.tensor, numbered,
    relTensor, finProdFinEquiv]

/-! Squaring for `n = 2`: `w_{11} = 2 u_{00} u_{11} + (1 + q) u_{01} u_{10}`. -/

example (K : Type*) [Field K] (q : K) :
    quantumCompleteIntersectionSquaring 2 K q =
      ![X 0 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2, 2 * X 0 * X 3 + (1 + C q) * X 1 * X 2] := by
  funext o
  simp only [quantumCompleteIntersectionSquaring, QuantumCompleteIntersections.basis,
    diagonalPolynomial_structAlg, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases o <;> simp (config := { decide := true }) [QuantumCompleteIntersections.tensor, numbered,
    relTensor, finProdFinEquiv] <;> ring

/-! The commutator for `n = 2`: `[y, x] = (q - 1) xy`. -/

example (K : Type*) [Field K] (q : K) :
    quantumCompleteIntersectionCommutator 2 K q (QuantumCompleteIntersections.basis 2 K q 1)
      (QuantumCompleteIntersections.basis 2 K q 2) = (q - 1) • QuantumCompleteIntersections.basis 2 K q 3 := by
  refine StructAlg.ext fun k => ?_
  rw [quantumCompleteIntersectionCommutator, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.mul_apply', LinearMap.flip_apply, LinearMap.mul_apply', StructAlg.sub_apply,
    QuantumCompleteIntersections.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_mul_basis_apply,
    StructAlg.smul_apply, StructAlg.basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [QuantumCompleteIntersections.tensor, numbered,
    relTensor, finProdFinEquiv]

end Catalogue.Tests.QuantumCompleteIntersections
