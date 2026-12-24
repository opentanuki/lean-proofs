import OpenTanuki.AlgebraicGroups.Triangular
import Catalogue.Basic

/-! The integral Heisenberg group and its truncated group algebra product: O000884 (Integral
Heisenberg group) and M002863 (Truncated integral Heisenberg group algebra multiplication).

The integral Heisenberg group `H_3(ℤ)` is the group of points over `ℤ` of the Heisenberg group of
degree `3` (the framework's `(MatrixAlgGroup.heisenberg ℤ 1).points ℤ`), the integer matrices
`[[1, a, c], [0, 1, b], [0, 0, 1]]`, with `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')`.
The truncated product acts on the triples in the box `{0, …, n - 1}³`, the triple `(a, b, c)` having
the index `finProdFinEquiv (finProdFinEquiv (a, b), c)`, with values in the triples with
`0 ≤ a, b ≤ 2n - 2` and `0 ≤ c ≤ n² - 1`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups

/-- The integral Heisenberg group `H_3(ℤ)`, the points over the integers of the Heisenberg group of
degree `3`, the integer unitriangular `3 × 3` matrices. -/
abbrev IntegralHeisenbergGroup : Type :=
  (MatrixAlgGroup.heisenberg.{0, 0} ℤ 1).points ℤ

/-- The structure tensor of the truncated product: the entry for input triples `(a, b, c)` and
`(a', b', c')` in the box and an output triple is `1` when the output triple is
`(a + a', b + b', c + c' + ab')`. -/
def IntegralHeisenbergGroup.truncatedTensor (R : Type*) [CommRing R] (n : ℕ) :
    Tensor (n * n * n) (n * n * n) ((2 * n - 1) * (2 * n - 1) * (n * n)) R :=
  fun i j k =>
    let x := finProdFinEquiv.symm i
    let y := finProdFinEquiv.symm j
    let z := finProdFinEquiv.symm k
    let a := (finProdFinEquiv.symm x.1).1
    let b := (finProdFinEquiv.symm x.1).2
    let a' := (finProdFinEquiv.symm y.1).1
    let b' := (finProdFinEquiv.symm y.1).2
    if ((finProdFinEquiv.symm z.1).1 : ℕ) = a + a' ∧ ((finProdFinEquiv.symm z.1).2 : ℕ) = b + b' ∧
        (z.2 : ℕ) = x.2 + y.2 + a * b' then 1 else 0

/-- The product of the group algebra of `H_3(ℤ)` on the elements supported on the box
`{0, …, n - 1}³` of triples, with values in the span of the triples with `0 ≤ a, b ≤ 2n - 2` and
`0 ≤ c ≤ n² - 1`, in lexicographic order. -/
def truncatedIntegralHeisenbergGroupAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n * n * n) → R) →ₗ[R] (Fin (n * n * n) → R) →ₗ[R]
      (Fin ((2 * n - 1) * (2 * n - 1) * (n * n)) → R) :=
  tensorBilin (IntegralHeisenbergGroup.truncatedTensor R n)

end Catalogue
