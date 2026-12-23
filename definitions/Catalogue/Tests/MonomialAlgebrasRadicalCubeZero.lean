import Catalogue.MonomialAlgebrasRadicalCubeZero
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the definitions of the monomial algebras with radical cube zero against the records
O000271, M000521, M000828, and M000829, for two letters and `S = (x_1x_1, x_1x_2, x_2x_1)`, in
the unital version (basis `1, x_1, x_2, x_1x_1, x_1x_2, x_2x_1`) and the nonunital one (basis
`x_1, x_2, x_1x_1, x_1x_2, x_2x_1`). The tables were computed outside Lean from the record's rule
that two letters multiply to their word when it lies in `S`, that `1` is the identity, and that
every other product vanishes. The commutator `[x_1, x_2] = x_1x_2 - x_2x_1` follows. -/

namespace Catalogue.Tests.MonomialAlgebrasRadicalCubeZero

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The words `x_1x_1, x_1x_2, x_2x_1`. -/
private def S : Fin 3 ↪ Fin 2 × Fin 2 := ⟨![(0, 0), (0, 1), (1, 0)], by decide⟩

example : ∀ x y z : Fin 6, MonomialAlgebrasRadicalCubeZero.tensor 2 3 S true (ZMod 3) x y z =
    (![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ZMod 3) x y z := by
  decide

example : ∀ x y z : Fin 5, MonomialAlgebrasRadicalCubeZero.tensor 2 3 S false (ZMod 3) x y z =
    (![![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]] : Fin 5 → Fin 5 → Fin 5 → ZMod 3) x y z := by
  decide

/-! The identity of the unital algebra is the basis element with index `0`. -/

example (F : Type*) [Field F] :
    (1 : MonomialAlgebrasRadicalCubeZero 2 3 S true F) = MonomialAlgebrasRadicalCubeZero.basis 2 3 S true F 0 := by
  refine StructAlg.ext fun k => ?_
  rw [MonomialAlgebrasRadicalCubeZero.basis, StructAlg.basis_apply]
  fin_cases k <;> rfl

/-! The commutator `[x_1, x_2] = x_1x_2 - x_2x_1` in the nonunital algebra. -/

example : ∀ k, monomialRadicalCubeZeroCommutator 2 3 S false (ZMod 3)
    (show MonomialAlgebrasRadicalCubeZero 2 3 S false (ZMod 3) from fun i => if (i : ℕ) = 0 then 1 else 0)
    (show MonomialAlgebrasRadicalCubeZero 2 3 S false (ZMod 3) from fun i => if (i : ℕ) = 1 then 1 else 0) k =
      if (k : ℕ) = 3 then 1 else if (k : ℕ) = 4 then -1 else 0 := by
  intro k
  rw [monomialRadicalCubeZeroCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, LinearMap.mul_apply', StructAlg.sub_apply]
  revert k
  decide

/-! Squaring in the nonunital algebra: the coordinates of `u^2` at `x_1x_1`, `x_1x_2`, and `x_2x_1` are
`u_1^2`, `u_1 u_2`, and `u_2 u_1`, and those at the letters vanish. -/

example (F : Type*) [Field F] :
    monomialRadicalCubeZeroSquaring 2 3 S false F = ![0, 0, X 0 * X 0, X 0 * X 1, X 1 * X 0] := by
  funext o
  simp only [monomialRadicalCubeZeroSquaring, MonomialAlgebrasRadicalCubeZero.basis,
    diagonalPolynomial_structAlg, Fin.sum_univ_succ]
  fin_cases o <;> simp (config := { decide := true }) [MonomialAlgebrasRadicalCubeZero.tensor, numbered,
    relTensor, MonomialAlgebrasRadicalCubeZero.indexEquiv, MonomialAlgebrasRadicalCubeZero.IsProduct, S]

/-! A set of words not in lexicographic order, `S' = (x_2x_1, x_1x_1, x_2x_2)`, in the unital version (basis
`1, x_1, x_2, x_2x_1, x_1x_1, x_2x_2`): the table and a square, computed outside Lean. -/

/-- The words `x_2x_1, x_1x_1, x_2x_2`. -/
private def S' : Fin 3 ↪ Fin 2 × Fin 2 := ⟨![(1, 0), (0, 0), (1, 1)], by decide⟩

example : ∀ x y z : Fin 6, MonomialAlgebrasRadicalCubeZero.tensor 2 3 S' true (ZMod 3) x y z =
    (![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ZMod 3) x y z := by
  decide

example : ∀ o : Fin 6, MvPolynomial.eval (![1, 2, 1, 1, 0, 2] : Fin 6 → ZMod 3)
    (monomialRadicalCubeZeroSquaring 2 3 S' true (ZMod 3) o) = (![1, 1, 2, 1, 1, 2] : Fin 6 → ZMod 3) o := by
  intro o
  rw [monomialRadicalCubeZeroSquaring, MonomialAlgebrasRadicalCubeZero.basis,
    eval_diagonalPolynomial_structAlg (T := MonomialAlgebrasRadicalCubeZero.tensor 2 3 S' true (ZMod 3))
      (![1, 2, 1, 1, 0, 2] : Fin 6 → ZMod 3)]
  revert o
  decide

end Catalogue.Tests.MonomialAlgebrasRadicalCubeZero
