import Catalogue.BooleanUnionSemilatticeAlgebras

/-! Checks of the Boolean union semilattice definitions against the records O000286, M000536,
M000872, and M000911. The products `e_S e_T = e_{S ∪ T}` for `n = 3`, the square for `n = 1`,
and the zeta transform for `n = 2` were computed outside Lean from the records, with the subsets
numbered by the binary numbers whose bits mark their elements. -/

namespace Catalogue.Tests.BooleanUnionSemilatticeAlgebras

open Catalogue OpenTanuki MvPolynomial Module BooleanUnionSemilatticeAlgebras

/-! The products `e_S e_T = e_{S ∪ T}` in `F[2^[3], ∪]`: `{1}{2} = {1, 2}`, `{1, 3}{2} = {1, 2, 3}`,
`{1, 2}{2, 3} = {1, 2, 3}`, `{3}{3} = {3}`, `{1, 2, 3}∅ = {1, 2, 3}`, `∅{1, 3} = {1, 3}`,
`{2, 3}{1} = {1, 2, 3}`, and `{2}{1, 3} = {1, 2, 3}`. -/

example (F : Type*) [Field F] : basis 3 F 1 * basis 3 F 2 = basis 3 F 3 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : basis 3 F 5 * basis 3 F 2 = basis 3 F 7 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : basis 3 F 3 * basis 3 F 6 = basis 3 F 7 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : basis 3 F 4 * basis 3 F 4 = basis 3 F 4 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : basis 3 F 7 * basis 3 F 0 = basis 3 F 7 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : basis 3 F 0 * basis 3 F 5 = basis 3 F 5 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : basis 3 F 6 * basis 3 F 1 = basis 3 F 7 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : basis 3 F 2 * basis 3 F 5 = basis 3 F 7 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

/-- The identity is `e_∅`. -/
example (F : Type*) [Field F] : (1 : BooleanUnionSemilatticeAlgebras 3 F) = basis 3 F 0 := by
  rw [basis, ListMonoid.basisOfLength_apply]
  exact ListMonoid.one_eq_basis _ F (by decide)

/-- The multiplication map on basis elements: `e_{1} e_{2} = e_{1,2}` in `F[2^[2], ∪]`. -/
example (F : Type*) [Field F] :
    booleanSemilatticeMultiplication 2 F (basis 2 F 1) (basis 2 F 2) = basis 2 F 3 := by
  rw [booleanSemilatticeMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basisOfLength_mul _ F _ (by decide)

/-! Squaring in `F[2^[1], ∪]` with the basis `e_∅, e_{1}`: `(a e_∅ + b e_{1})^2 = a^2 e_∅ +
(2ab + b^2) e_{1}`. -/

example (F : Type*) [Field F] :
    booleanSemilatticeSquaring 1 F = ![X 0 ^ 2, 2 * X 0 * X 1 + X 1 ^ 2] := by
  have h00 : basis 1 F 0 * basis 1 F 0 = basis 1 F 0 :=
    ListMonoid.basisOfLength_mul _ F _ (by decide)
  have h01 : basis 1 F 0 * basis 1 F 1 = basis 1 F 1 :=
    ListMonoid.basisOfLength_mul _ F _ (by decide)
  have h10 : basis 1 F 1 * basis 1 F 0 = basis 1 F 1 :=
    ListMonoid.basisOfLength_mul _ F _ (by decide)
  have h11 : basis 1 F 1 * basis 1 F 1 = basis 1 F 1 :=
    ListMonoid.basisOfLength_mul _ F _ (by decide)
  funext k
  fin_cases k <;>
    simp [booleanSemilatticeSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_two,
      h00, h01, h10, h11] <;> ring

/-- Squaring in `F[2^[2], ∪]`, the coordinate of `e_{1,2}`: the pairs of subsets of `{1, 2}` with
union `{1, 2}` are `(∅, {1,2})`, `({1}, {2})`, `({1}, {1,2})`, `({2}, {1,2})`, `({1,2}, {1,2})` and
their reverses. -/
example (F : Type*) [Field F] :
    booleanSemilatticeSquaring 2 F 3 =
      2 * X 0 * X 3 + 2 * X 1 * X 2 + 2 * X 1 * X 3 + 2 * X 2 * X 3 + X 3 ^ 2 := by
  simp only [booleanSemilatticeSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    BooleanUnionSemilatticeAlgebras.basis, ListMonoid.basisOfLength_repr_mul,
    sum_fin_of_eq (show 2 ^ 2 = 4 by norm_num), Fin.sum_univ_four]
  simp (config := { decide := true })
  ring

/-! The zeta transform for `n = 2`: `x̂ = (x_∅, x_∅ + x_{1}, x_∅ + x_{2},
x_∅ + x_{1} + x_{2} + x_{1,2})`. -/

example (F : Type*) [Field F] (x : BooleanUnionSemilatticeAlgebras 2 F) :
    booleanSemilatticeFourierTransform 2 F x =
      ![(basis 2 F).repr x 0, (basis 2 F).repr x 0 + (basis 2 F).repr x 1,
        (basis 2 F).repr x 0 + (basis 2 F).repr x 2,
        (basis 2 F).repr x 0 + (basis 2 F).repr x 1 + (basis 2 F).repr x 2 +
          (basis 2 F).repr x 3] := by
  funext k
  fin_cases k <;>
    simp [booleanSemilatticeFourierTransform, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end Catalogue.Tests.BooleanUnionSemilatticeAlgebras
