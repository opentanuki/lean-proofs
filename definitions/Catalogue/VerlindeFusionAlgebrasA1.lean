import Catalogue.Support.HopfQuiverLocal

/-! The Verlinde fusion algebras of type `A1` and their maps: O000299 (Verlinde fusion algebras of
type A1), M000549 (Multiplication of the A1 Verlinde fusion algebras), M000897 (A1 Verlinde fusion
algebra squaring), and M000917 (A1 Verlinde fusion algebra Fourier transform).

The algebra `V_k(sl_2)` has the basis `V_0, …, V_k`, where `V_i` has the index `i`, and the product
`V_i V_j := ∑_l V_l` over the `l` with `|i - j| ≤ l ≤ min(i + j, 2k - i - j)` and `i + j + l`
even. No `Ring` instance is given: the associativity of this product, which the record derives
from the Verlinde formula, is not proved here; the tests check products for small levels. The
Fourier transform is defined over a field `F` with a primitive `2(k + 2)`-th root of unity `q`, with
`[m]_t := t^(m-1) + t^(m-3) + ⋯ + t^(1-m)`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

/-- The fusion coefficients of `V_k(sl_2)`: the coefficient of `V_l` in `V_i V_j` is `1` when
`|i - j| ≤ l ≤ min(i + j, 2k - i - j)` and `i + j + l` is even, and `0` otherwise. -/
def VerlindeFusionAlgebrasA1.tensor (k : ℕ) (F : Type*) [Field F] : Tensor (k + 1) (k + 1) (k + 1) F :=
  fun i j l => if (((i : ℤ) - j).natAbs ≤ (l : ℕ) ∧ (l : ℕ) ≤ min ((i : ℕ) + j) (2 * k - i - j) ∧
    Even ((i : ℕ) + j + l)) then 1 else 0

/-- The Verlinde fusion algebra `V_k(sl_2)` of type `A1` at level `k` over a field `F`: the algebra
with basis `V_0, …, V_k` and the product `V_i V_j := ∑_l V_l` over `|i - j| ≤ l ≤ min(i + j,
2k - i - j)` with `i + j + l` even. The record takes `k ≥ 1`; the definition also allows `k = 0`. -/
abbrev VerlindeFusionAlgebrasA1 (k : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (VerlindeFusionAlgebrasA1.tensor k F)

/-- The basis `V_0, …, V_k` of `V_k(sl_2)`, in which `V_i` has the index `i`. -/
noncomputable def VerlindeFusionAlgebrasA1.basis (k : ℕ) (F : Type*) [Field F] :
    Basis (Fin (k + 1)) F (VerlindeFusionAlgebrasA1 k F) :=
  StructAlg.basis

/-- The quantum integer `[m]_t := t^(m-1) + t^(m-3) + ⋯ + t^(1-m)`, the sum of `t^(m - 1 - 2j)` over
`0 ≤ j < m`. -/
def VerlindeFusionAlgebrasA1.qInt {F : Type*} [Field F] (t : F) (m : ℕ) : F :=
  ∑ j ∈ range m, t ^ ((m : ℤ) - 1 - 2 * j)

/-- The multiplication `(x, y) ↦ xy` of `V_k(sl_2)`. -/
noncomputable def verlindeA1FusionMultiplication (k : ℕ) (F : Type*) [Field F] :
    VerlindeFusionAlgebrasA1 k F →ₗ[F] VerlindeFusionAlgebrasA1 k F →ₗ[F] VerlindeFusionAlgebrasA1 k F :=
  LinearMap.mul F (VerlindeFusionAlgebrasA1 k F)

/-- Squaring `x ↦ xx` in `V_k(sl_2)`: the coordinates of the square in the basis `V_0, …, V_k`, as
polynomials in the coordinates of `x`. -/
noncomputable def verlindeA1FusionSquaring (k : ℕ) (F : Type*) [Field F] :
    Fin (k + 1) → MvPolynomial (Fin (k + 1)) F :=
  diagonalPolynomial (VerlindeFusionAlgebrasA1.basis k F) (VerlindeFusionAlgebrasA1.basis k F)
    (LinearMap.mul F (VerlindeFusionAlgebrasA1 k F))

/-- The Fourier transform of `V_k(sl_2)` for a primitive `2(k + 2)`-th root of unity `q`: the
linear map to `F^(k+1)` with `x̂_l := ∑_{i=0}^{k} [i + 1]_{q^(l+1)} x_i` for `0 ≤ l ≤ k`. -/
noncomputable def verlindeA1FusionFourierTransform (k : ℕ) (F : Type*) [Field F] (q : F)
    (_hq : IsPrimitiveRoot q (2 * (k + 2))) : VerlindeFusionAlgebrasA1 k F →ₗ[F] (Fin (k + 1) → F) :=
  (Matrix.of fun l i : Fin (k + 1) =>
      VerlindeFusionAlgebrasA1.qInt (q ^ ((l : ℕ) + 1)) ((i : ℕ) + 1)).mulVecLin ∘ₗ
    (VerlindeFusionAlgebrasA1.basis k F).equivFun.toLinearMap

end Catalogue
