import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.LeibnizZinbiel

/-! The one-parametric filiform Leibniz algebras `F_n(θ)` and their maps: O000244 (One-parametric
filiform Leibniz algebras), M000494 (Multiplication of the one-parametric filiform Leibniz
algebras), M000751 (One-parametric filiform Leibniz algebra squaring), M000752 (One-parametric
filiform Leibniz algebra commutator), and M000753 (One-parametric filiform Leibniz algebra
associator).

The algebra `F_n(θ)` is given by its structure constants in the basis `e_1, …, e_n`, where `e_i` has
index `i - 1`, and these agree with the library's tensor `Tensor.filiformLeibniz`. The squaring map
takes as variables the coordinates of its input in this basis. The definitions make sense for every
`n`, and the record takes `n ≥ 3`, where the two kinds of products are distinct. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `F_n(θ)`: with `e_i` at index `i - 1`, the only nonzero products
of basis elements are `e_i e_1 := e_{i+1}` for `2 ≤ i ≤ n - 1` and `e_1 e_2 := θ e_n`. -/
def OneParametricFiliformLeibnizAlgebras.tensor (n : ℕ)
    {R : Type*} [CommRing R] (θ : R) : Tensor n n n R :=
  fun a b c =>
    if (b : ℕ) = 0 ∧ 2 ≤ (a : ℕ) + 1 ∧ (a : ℕ) + 1 ≤ n - 1 ∧ (c : ℕ) = a + 1 then 1
    else if (a : ℕ) = 0 ∧ (b : ℕ) = 1 ∧ (c : ℕ) = n - 1 then θ
    else 0

/-- The one-parametric filiform Leibniz algebra `F_n(θ)` over a field `F`, for `θ ∈ F`: the
algebra with basis `e_1, …, e_n` whose only nonzero products of basis elements are
`e_i e_1 := e_{i+1}` for `2 ≤ i ≤ n - 1` and `e_1 e_2 := θ e_n`. -/
abbrev OneParametricFiliformLeibnizAlgebras (n : ℕ) (F : Type*) [Field F] (θ : F) : Type _ :=
  StructAlg F (OneParametricFiliformLeibnizAlgebras.tensor n θ)

/-- The basis `e_1, …, e_n` of `F_n(θ)`. -/
noncomputable def OneParametricFiliformLeibnizAlgebras.basis (n : ℕ) (F : Type*) [Field F] (θ : F) :
    Basis (Fin (n)) F (OneParametricFiliformLeibnizAlgebras n F θ) :=
  StructAlg.basis

/-- The structure constants are the library's tensor `Tensor.filiformLeibniz`. -/
theorem OneParametricFiliformLeibnizAlgebras.tensor_eq (n : ℕ) {R : Type*} [CommRing R] (θ : R) :
    OneParametricFiliformLeibnizAlgebras.tensor n θ = Tensor.filiformLeibniz n θ := by
  funext a b c
  simp only [OneParametricFiliformLeibnizAlgebras.tensor, Tensor.filiformLeibniz]
  have := c.2
  split_ifs <;> first | rfl | omega

/-- The multiplication of `F_n(θ)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def filiformLeibnizMultiplication (n : ℕ) (F : Type*) [Field F] (θ : F) :
    OneParametricFiliformLeibnizAlgebras n F θ →ₗ[F]
      OneParametricFiliformLeibnizAlgebras n F θ →ₗ[F] OneParametricFiliformLeibnizAlgebras n F θ :=
  LinearMap.mul F (OneParametricFiliformLeibnizAlgebras n F θ)

/-- Squaring in `F_n(θ)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis
`e_1, …, e_n` as polynomials in the coordinates of `x`. -/
noncomputable def filiformLeibnizSquaring (n : ℕ) (F : Type*) [Field F] (θ : F) :
    Fin (n) → MvPolynomial (Fin (n)) F :=
  diagonalPolynomial (OneParametricFiliformLeibnizAlgebras.basis n F θ)
    (OneParametricFiliformLeibnizAlgebras.basis n F θ)
    (LinearMap.mul F (OneParametricFiliformLeibnizAlgebras n F θ))

/-- The commutator of `F_n(θ)`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`. -/
noncomputable def filiformLeibnizCommutator (n : ℕ) (F : Type*) [Field F] (θ : F) :
    OneParametricFiliformLeibnizAlgebras n F θ →ₗ[F]
      OneParametricFiliformLeibnizAlgebras n F θ →ₗ[F] OneParametricFiliformLeibnizAlgebras n F θ :=
  commutatorMap F (OneParametricFiliformLeibnizAlgebras n F θ)

/-- The associator of `F_n(θ)`, the trilinear map
`(x, y, z) ↦ (x, y, z) := (xy)z - x(yz)`. -/
noncomputable def filiformLeibnizAssociator (n : ℕ) (F : Type*) [Field F] (θ : F) :
    OneParametricFiliformLeibnizAlgebras n F θ →ₗ[F]
      OneParametricFiliformLeibnizAlgebras n F θ →ₗ[F]
        OneParametricFiliformLeibnizAlgebras n F θ →ₗ[F]
          OneParametricFiliformLeibnizAlgebras n F θ :=
  associatorMap F (OneParametricFiliformLeibnizAlgebras n F θ)

end Catalogue
