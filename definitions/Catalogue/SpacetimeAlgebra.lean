import Catalogue.Maps.CliffordOuterProduct
import Catalogue.Maps.CliffordInnerProduct
import Catalogue.Maps.CliffordConjugation
import Catalogue.Maps.CliffordRotorSandwichProduct
import Catalogue.Maps.CliffordSquaredNorm

/-! The spacetime algebra and its maps: O000343 (Spacetime algebra), M001222 (Spacetime algebra
product), M001223 (Spacetime algebra squaring), M001224 (Spacetime algebra reversion), M001225
(Spacetime algebra outer product), M001226 (Spacetime algebra inner product), M001227 (Spacetime
algebra rotor sandwich product), M001612 (Spacetime algebra squared norm), and M001613 (Spacetime
algebra inverse).

The spacetime algebra is the Clifford algebra `Cl_{1,3}(R)` of `Catalogue.CliffordAlgebras`, where
`γ_μ` is the generator `e_{μ+1}`, so that the blade `γ_S`, `S ⊆ {0, 1, 2, 3}`, is `e_{S+1}` and has
the same index `∑ s ∈ S, 2^s`. Its structure constants are
`γ_S γ_T = (-1)^N(S, T) η(S ∩ T) γ_{S △ T}`, those of the Clifford algebra whose generators square
to `η_0 = 1` and `η_1 = η_2 = η_3 = -1` (`SpacetimeAlgebra.structureTensor_basis`). Its maps are
those of `Cl_{1,3}(R)`. The rotor sandwich product takes an even element by its coordinates in the
even blades `1, γ_{01}, γ_{02}, γ_{12}, γ_{03}, γ_{13}, γ_{23}, γ_{0123}` and a vector by its
coordinates in `γ_0, …, γ_3`, and the inverse, over a field, is the record's formula
`D(x)⁻¹ x̄ m(x x̄)` applied to the generic element. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The spacetime algebra `Cl_{1,3}(R)` over a commutative ring `R`, the Clifford algebra of
Minkowski space of signature `(+, -, -, -)`: the free `R`-module with basis `γ_S`,
`S ⊆ {0, 1, 2, 3}`, and the product `γ_S γ_T := (-1)^N(S, T) η(S ∩ T) γ_{S △ T}`, where
`η(A) := (-1)^|A ∖ {0}|`. -/
abbrev SpacetimeAlgebra (R : Type*) [CommRing R] : Type _ :=
  CliffordAlgebras 1 3 R

/-- The basis `γ_S` of the spacetime algebra, `S ⊆ {0, 1, 2, 3}`, ordered by `∑ s ∈ S, 2^s`:
`1, γ_0, γ_1, γ_{01}, γ_2, γ_{02}, γ_{12}, γ_{012}, γ_3, γ_{03}, γ_{13}, γ_{013}, γ_{23}, γ_{023},
γ_{123}, γ_{0123}`. -/
noncomputable def SpacetimeAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin 16) R (SpacetimeAlgebra R) :=
  CliffordAlgebras.basis 1 3 R

/-- The structure constants of the spacetime algebra in the basis `γ_S` are those of the Clifford
algebra whose generators `γ_0, γ_1, γ_2, γ_3` square to `1, -1, -1, -1`:
`γ_S γ_T = (-1)^N(S, T) η(S ∩ T) γ_{S △ T}`. -/
theorem SpacetimeAlgebra.structureTensor_basis (R : Type*) [CommRing R] :
    structureTensor (SpacetimeAlgebra.basis R) = Blade.tensor ![(1 : R), -1, -1, -1] := by
  rw [SpacetimeAlgebra.basis, CliffordAlgebras.structureTensor_basis',
    CliffordAlgebras.tensor_eq_blade]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The product of the spacetime algebra, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_U := ∑_{S △ T = U} (-1)^N(S, T) η(S ∩ T) x_S y_T`. -/
noncomputable def spacetimeAlgebraProduct (R : Type*) [CommRing R] :
    SpacetimeAlgebra R →ₗ[R] SpacetimeAlgebra R →ₗ[R] SpacetimeAlgebra R :=
  LinearMap.mul R (SpacetimeAlgebra R)

/-- Squaring in the spacetime algebra, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis
`γ_S` as polynomials in the coordinates of `x`. -/
noncomputable def spacetimeAlgebraSquaring (R : Type*) [CommRing R] :
    Fin 16 → MvPolynomial (Fin 16) R :=
  diagonalPolynomial (SpacetimeAlgebra.basis R) (SpacetimeAlgebra.basis R)
    (LinearMap.mul R (SpacetimeAlgebra R))

/-- The reversion `x̃ := ∑_S (-1)^(|S|(|S|-1)/2) x_S γ_S` of the spacetime algebra, the reversion
of `Cl_{1,3}(R)`, which negates the bivectors and trivectors. -/
noncomputable def spacetimeAlgebraReversion (R : Type*) [CommRing R] :
    SpacetimeAlgebra R →ₗ[R] SpacetimeAlgebra R :=
  cliffordReversion 1 3 R

/-- The outer product of the spacetime algebra, with coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T`: the outer product of `Cl_{1,3}(R)`. -/
noncomputable def spacetimeAlgebraOuterProduct (R : Type*) [CommRing R] :
    SpacetimeAlgebra R →ₗ[R] SpacetimeAlgebra R →ₗ[R] SpacetimeAlgebra R :=
  cliffordOuterProduct 1 3 R

/-- The inner product of the spacetime algebra, with coordinates
`z_U := ∑_{S △ T = U, S ⊆ T or T ⊆ S} (-1)^N(S, T) η(S ∩ T) x_S y_T`: the inner product of
`Cl_{1,3}(R)`. -/
noncomputable def spacetimeAlgebraInnerProduct (R : Type*) [CommRing R] :
    SpacetimeAlgebra R →ₗ[R] SpacetimeAlgebra R →ₗ[R] SpacetimeAlgebra R :=
  cliffordInnerProduct 1 3 R

/-- The rotor sandwich product `w := V v Ṽ` of the spacetime algebra for an even element `V`, given
by its coordinates in `1, γ_{01}, γ_{02}, γ_{12}, γ_{03}, γ_{13}, γ_{23}, γ_{0123}`, and a vector
`v = v_0 γ_0 + v_1 γ_1 + v_2 γ_2 + v_3 γ_3`: the coordinates in `γ_0, …, γ_3` of the part of grade
one `⟨V v Ṽ⟩_1`, as polynomials in the coordinates of `V` followed by those of `v`, the rotor
sandwich product of `Cl_{1,3}(R)`. The definition keeps the part of grade one; that the other parts
of `V v Ṽ` vanish is as checked symbolically outside Lean, not in Lean. -/
noncomputable def spacetimeAlgebraRotorSandwichProduct (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin 12) R :=
  cliffordRotorSandwichProduct 1 3 R

/-- The squared norm `N(x) := ⟨x x̃⟩_0 = ∑_S η(S) x_S^2` of the spacetime algebra, where `η(S)` is
`-1` raised to the number of spatial indices `1, 2, 3` in `S`, as a polynomial in the coordinates
of `x`: the squared norm of `Cl_{1,3}(R)`. -/
noncomputable def spacetimeAlgebraSquaredNorm (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin 16) R :=
  cliffordSquaredNorm 1 3 R

/-- The inverse formula of the spacetime algebra over a field `K`: `D(x)⁻¹ x̄ m(x x̄)`, where `x̄`
is the Clifford conjugate of `x`, `m` negates the parts of grades `3` and `4`, and `D(x)` is the
coefficient of `1` in `x x̄ m(x x̄)`. -/
noncomputable def SpacetimeAlgebra.inverseFormula (K : Type*) [Field K] (x : SpacetimeAlgebra K) :
    SpacetimeAlgebra K :=
  let y := x * cliffordConjugation 1 3 K x
  let my := StructAlg.diagMap (fun a : Fin 16 =>
    if (univ.filter fun s : Fin 4 => (a : ℕ).testBit s).card = 3 ∨
        (univ.filter fun s : Fin 4 => (a : ℕ).testBit s).card = 4 then (-1 : K) else 1) y
  ((y * my) 0)⁻¹ • (cliffordConjugation 1 3 K x * my)

/-- The inverse `x⁻¹ := D(x)⁻¹ x̄ m(x x̄)` in the spacetime algebra over a field `F`, where `D(x)`
is the coefficient of `1` in `x x̄ m(x x̄)`: its coordinates as rational functions of the
coordinates of `x`, the formula `SpacetimeAlgebra.inverseFormula` at the generic element. That
`x x̄ m(x x̄)` has no other part is as checked symbolically outside Lean, not in Lean. -/
noncomputable def spacetimeAlgebraInverse (F : Type*) [Field F] :
    Fin 16 → StraightLine.Division.RatFun 16 F :=
  SpacetimeAlgebra.inverseFormula _ (StructAlg.equivFun.symm (StraightLine.Division.vars 16 F))

end Catalogue
