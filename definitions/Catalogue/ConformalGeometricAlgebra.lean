import Catalogue.Maps.CliffordOuterProduct
import Catalogue.Maps.CliffordLeftContraction
import Catalogue.Maps.CliffordConjugation
import Catalogue.Maps.CliffordGradeInvolution
import Catalogue.Maps.CliffordRotorSandwichProduct
import Catalogue.Maps.CliffordSquaredNorm

/-! Conformal geometric algebra and its maps: O000347 (Conformal geometric algebra), M001242
(product), M001243 (squaring), M001244 (reversion), M001245 (outer product), M001246 (left
contraction), M001247 (rotor sandwich product), M001620 (squared norm), and M001621 (inverse).

Conformal geometric algebra is the Clifford algebra `Cl_{4,1}(R)` of `Catalogue.CliffordAlgebras`,
with the same basis of blades `e_S`, `S ⊆ {1, …, 5}`, ordered by `∑ s ∈ S, 2^(s-1)`. Its structure
constants are `e_S e_T = (-1)^N(S, T) ε(S ∩ T) e_{S △ T}` with `ε_1 = ⋯ = ε_4 = 1` and `ε_5 = -1`
(`ConformalGeometricAlgebra.structureTensor_basis`), and its maps are those of `Cl_{4,1}(R)`. The
rotor sandwich product takes an even element by its coordinates in the sixteen even blades in the
order of their indices and a vector by its coordinates in `e_1, …, e_5`, and the inverse, over a
field, is the record's formula `D(x)⁻¹ x̄ x̂ x̃ m(w)` applied to the generic element. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- Conformal geometric algebra `Cl_{4,1}(R)` over a commutative ring `R`: the free `R`-module with
basis `e_S`, `S ⊆ {1, …, 5}`, and the product `e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`, where
`e_1^2 = e_2^2 = e_3^2 = e_4^2 = 1` and `e_5^2 = -1`. -/
abbrev ConformalGeometricAlgebra (R : Type*) [CommRing R] : Type _ :=
  CliffordAlgebras 4 1 R

/-- The basis of blades `e_S` of conformal geometric algebra, `S ⊆ {1, …, 5}`, ordered by
`∑ s ∈ S, 2^(s-1)`. -/
noncomputable def ConformalGeometricAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin 32) R (ConformalGeometricAlgebra R) :=
  CliffordAlgebras.basis 4 1 R

/-- The structure constants of conformal geometric algebra in the basis of blades are those of the
Clifford algebra whose generators `e_1, …, e_5` square to `1, 1, 1, 1, -1`. -/
theorem ConformalGeometricAlgebra.structureTensor_basis (R : Type*) [CommRing R] :
    structureTensor (ConformalGeometricAlgebra.basis R) = Blade.tensor ![(1 : R), 1, 1, 1, -1] := by
  rw [ConformalGeometricAlgebra.basis, CliffordAlgebras.structureTensor_basis',
    CliffordAlgebras.tensor_eq_blade]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The product of conformal geometric algebra, the bilinear map `(x, y) ↦ xy`, whose coordinates
are `z_U := ∑_{S △ T = U} (-1)^N(S, T) ε(S ∩ T) x_S y_T`. -/
noncomputable def conformalGeometricAlgebraProduct (R : Type*) [CommRing R] :
    ConformalGeometricAlgebra R →ₗ[R] ConformalGeometricAlgebra R →ₗ[R]
      ConformalGeometricAlgebra R :=
  LinearMap.mul R (ConformalGeometricAlgebra R)

/-- Squaring in conformal geometric algebra, `x ↦ x^2 := xx`: the coordinates of `x^2` in the
basis of blades as polynomials in the coordinates of `x`. -/
noncomputable def conformalGeometricAlgebraSquaring (R : Type*) [CommRing R] :
    Fin 32 → MvPolynomial (Fin 32) R :=
  diagonalPolynomial (ConformalGeometricAlgebra.basis R) (ConformalGeometricAlgebra.basis R)
    (LinearMap.mul R (ConformalGeometricAlgebra R))

/-- The reversion `x̃ := ∑_S (-1)^(|S|(|S|-1)/2) x_S e_S` of conformal geometric algebra, the
reversion of `Cl_{4,1}(R)`. -/
noncomputable def conformalGeometricAlgebraReversion (R : Type*) [CommRing R] :
    ConformalGeometricAlgebra R →ₗ[R] ConformalGeometricAlgebra R :=
  cliffordReversion 4 1 R

/-- The outer product of conformal geometric algebra, with coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T`: the outer product of `Cl_{4,1}(R)`. -/
noncomputable def conformalGeometricAlgebraOuterProduct (R : Type*) [CommRing R] :
    ConformalGeometricAlgebra R →ₗ[R] ConformalGeometricAlgebra R →ₗ[R]
      ConformalGeometricAlgebra R :=
  cliffordOuterProduct 4 1 R

/-- The left contraction of conformal geometric algebra, with coordinates
`z_U := ∑_{S ⊆ T, T ∖ S = U} (-1)^N(S, T) ε(S) x_S y_T`, where `ε(S)` is `-1` when `5 ∈ S` and `1`
otherwise: the left contraction of `Cl_{4,1}(R)`. -/
noncomputable def conformalGeometricAlgebraLeftContraction (R : Type*) [CommRing R] :
    ConformalGeometricAlgebra R →ₗ[R] ConformalGeometricAlgebra R →ₗ[R]
      ConformalGeometricAlgebra R :=
  cliffordLeftContraction 4 1 R

/-- The rotor sandwich product `w := ⟨V X Ṽ⟩_1` of conformal geometric algebra for an even element
`V`, given by its coordinates in the sixteen even blades `1, e_{12}, e_{13}, e_{23}, e_{14}, e_{24},
e_{34}, e_{1234}, e_{15}, e_{25}, e_{35}, e_{1235}, e_{45}, e_{1245}, e_{1345}, e_{2345}`, and a
vector `X = ∑_i X_i e_i`: the coordinates of `w` in `e_1, …, e_5` as polynomials in the coordinates
of `V` followed by those of `X`, the rotor sandwich product of `Cl_{4,1}(R)`. -/
noncomputable def conformalGeometricAlgebraRotorSandwichProduct (R : Type*) [CommRing R] :
    Fin 5 → MvPolynomial (Fin 21) R :=
  cliffordRotorSandwichProduct 4 1 R

/-- The squared norm `N(x) := ⟨x x̃⟩_0 = ∑_S ε(S) x_S^2` of conformal geometric algebra, where
`ε(S)` is `-1` when `5 ∈ S` and `1` otherwise, as a polynomial in the coordinates of `x`: the
squared norm of `Cl_{4,1}(R)`. -/
noncomputable def conformalGeometricAlgebraSquaredNorm (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin 32) R :=
  cliffordSquaredNorm 4 1 R

/-- The linear map `m` of conformal geometric algebra that negates the parts of grades `1` and `4`,
multiplying the coordinate at `e_S` by `-1` when `|S|` is `1` or `4`. -/
def ConformalGeometricAlgebra.negateGradesOneFour (K : Type*) [CommRing K] :
    ConformalGeometricAlgebra K →ₗ[K] ConformalGeometricAlgebra K :=
  StructAlg.diagMap fun a : Fin 32 =>
    if (univ.filter fun s : Fin 5 => (a : ℕ).testBit s).card = 1 ∨
        (univ.filter fun s : Fin 5 => (a : ℕ).testBit s).card = 4 then -1 else 1

/-- The inverse formula of conformal geometric algebra over a field `K`: `D(x)⁻¹ x̄ x̂ x̃ m(w)`,
where `x̄`, `x̂`, and `x̃` are the Clifford conjugate, grade involution, and reversion of `x`,
`w := x x̄ x̂ x̃`, `m` negates the parts of grades `1` and `4`, and `D(x)` is the coefficient of `1`
in `w m(w)`. -/
noncomputable def ConformalGeometricAlgebra.inverseFormula (K : Type*) [Field K]
    (x : ConformalGeometricAlgebra K) : ConformalGeometricAlgebra K :=
  let y := cliffordConjugation 4 1 K x * cliffordGradeInvolution 4 1 K x * cliffordReversion 4 1 K x
  let w := x * y
  let mw := ConformalGeometricAlgebra.negateGradesOneFour K w
  ((w * mw) 0)⁻¹ • (y * mw)

/-- The inverse formula from the intermediate values `y₁ = x̄ x̂`, `y = y₁ x̃`, `w = x y`, the
coefficient `d` of `1` in `w m(w)`, and `z = y m(w)`: it is `d⁻¹ z`. -/
theorem ConformalGeometricAlgebra.inverseFormula_eq_of {K : Type*} [Field K]
    {x y₁ y w z : ConformalGeometricAlgebra K} {d : K}
    (h₁ : cliffordConjugation 4 1 K x * cliffordGradeInvolution 4 1 K x = y₁)
    (h₂ : y₁ * cliffordReversion 4 1 K x = y) (h₃ : x * y = w)
    (h₄ : (w * ConformalGeometricAlgebra.negateGradesOneFour K w) 0 = d)
    (h₅ : y * ConformalGeometricAlgebra.negateGradesOneFour K w = z) :
    ConformalGeometricAlgebra.inverseFormula K x = d⁻¹ • z := by
  subst h₁ h₂ h₃ h₄ h₅
  rfl

/-- The inverse `x⁻¹ := D(x)⁻¹ x̄ x̂ x̃ m(w)` in conformal geometric algebra over a field `F`, where
`w := x x̄ x̂ x̃` and `D(x)` is the coefficient of `1` in `w m(w)`: its coordinates as rational
functions of the coordinates of `x`, the formula `ConformalGeometricAlgebra.inverseFormula` at the
generic element. That `w m(w)` has no other part is as checked symbolically outside Lean, not in
Lean. -/
noncomputable def conformalGeometricAlgebraInverse (F : Type*) [Field F] :
    Fin 32 → StraightLine.Division.RatFun 32 F :=
  ConformalGeometricAlgebra.inverseFormula _
    (StructAlg.equivFun.symm (StraightLine.Division.vars 32 F))

end Catalogue
