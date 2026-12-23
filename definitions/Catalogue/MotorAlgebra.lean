import Catalogue.EvenCliffordAlgebras

/-! The motor algebra and its maps: O000346 (Motor algebra), M001239 (Motor algebra product),
M001240 (Motor algebra squaring), M001241 (Motor algebra reversion), M001618 (Motor algebra squared
bulk norm), and M001619 (Motor algebra inverse).

The motor algebra is the even Clifford algebra `Cl⁺_{3,0,1}(R)` of `Catalogue.EvenCliffordAlgebras`,
the even subalgebra of projective geometric algebra, whose null generator is written `e_0`: its
basis is `1, e_{01}, e_{02}, e_{12}, e_{03}, e_{13}, e_{23}, e_{0123}`, the blades of even grade in
the order of `∑ s ∈ S, 2^s`, and its structure constants are
`e_S e_T = (-1)^N(S, T) ε(S ∩ T) e_{S △ T}` with `ε_0 = 0` and `ε_1 = ε_2 = ε_3 = 1`
(`MotorAlgebra.structureTensor_basis`). Its product, squaring, reversion, and squared bulk norm are
those of `Cl⁺_{3,0,1}(R)`, and the inverse, over a field, is the record's formula
`a⁻² x̃ (a - b e_{0123})`, with `a` and `b` the record's explicit polynomials, applied to the
generic element. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The motor algebra `Cl⁺_{3,0,1}(R)` over a commutative ring `R`: the free `R`-module with basis
the blades `e_S` of even size, `S ⊆ {0, 1, 2, 3}`, and the product of projective geometric algebra,
`e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}` with `e_0^2 = 0` and `e_1^2 = e_2^2 = e_3^2 = 1`. -/
abbrev MotorAlgebra (R : Type*) [CommRing R] : Type _ :=
  EvenCliffordAlgebras 3 0 1 R

/-- The basis `1, e_{01}, e_{02}, e_{12}, e_{03}, e_{13}, e_{23}, e_{0123}` of the motor algebra. -/
noncomputable def MotorAlgebra.basis (R : Type*) [CommRing R] : Basis (Fin 8) R (MotorAlgebra R) :=
  EvenCliffordAlgebras.basis 3 0 1 R

/-- The structure constants of the motor algebra in its basis are those of the even subalgebra of
the Clifford algebra whose generators `e_0, e_1, e_2, e_3` square to `0, 1, 1, 1`. -/
theorem MotorAlgebra.structureTensor_basis (R : Type*) [CommRing R] :
    structureTensor (MotorAlgebra.basis R) = Blade.evenTensor ![(0 : R), 1, 1, 1] := by
  rw [MotorAlgebra.basis, EvenCliffordAlgebras.structureTensor_basis,
    EvenCliffordAlgebras.tensor_eq]
  congr 1
  funext i
  fin_cases i <;> simp [DegenerateCliffordAlgebras.square]

/-- The product of the motor algebra, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_U := ∑_{S △ T = U} (-1)^N(S, T) ε(S ∩ T) x_S y_T` for the subsets `U` of even size. -/
noncomputable def motorAlgebraProduct (R : Type*) [CommRing R] :
    MotorAlgebra R →ₗ[R] MotorAlgebra R →ₗ[R] MotorAlgebra R :=
  LinearMap.mul R (MotorAlgebra R)

/-- Squaring in the motor algebra, `x ↦ x^2 := xx`: the coordinates of `x^2` as polynomials in the
coordinates of `x`. -/
noncomputable def motorAlgebraSquaring (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin 8) R :=
  diagonalPolynomial (MotorAlgebra.basis R) (MotorAlgebra.basis R)
    (LinearMap.mul R (MotorAlgebra R))

/-- The reversion of the motor algebra,
`x̃ := x_∅ - x_{01} e_{01} - x_{02} e_{02} - x_{12} e_{12} - x_{03} e_{03} - x_{13} e_{13} -
x_{23} e_{23} + x_{0123} e_{0123}`, the reversion of `Cl⁺_{3,0,1}(R)`, which multiplies `e_S` by
`(-1)^(|S|/2)`. -/
noncomputable def motorAlgebraReversion (R : Type*) [CommRing R] :
    MotorAlgebra R →ₗ[R] MotorAlgebra R :=
  evenCliffordReversion 3 0 1 R

/-- The squared bulk norm `‖x‖² := ⟨x x̃⟩_0 = x_∅^2 + x_{12}^2 + x_{13}^2 + x_{23}^2` of the motor
algebra, as a polynomial in the coordinates of `x`: the squared norm of `Cl⁺_{3,0,1}(R)`, in which
the blades containing `e_0` have square norm `0`. -/
noncomputable def motorAlgebraSquaredBulkNorm (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin 8) R :=
  evenCliffordSquaredNorm 3 0 1 R

/-- The inverse formula of the motor algebra over a field `K`: `a⁻² x̃ (a - b e_{0123})`, where `x̃`
is the reversion of `x`, `a := x_∅^2 + x_{12}^2 + x_{13}^2 + x_{23}^2` is the squared bulk norm, and
`b := 2(x_∅ x_{0123} - x_{01} x_{23} + x_{02} x_{13} - x_{03} x_{12})`, the coordinates being in the
basis `1, e_{01}, e_{02}, e_{12}, e_{03}, e_{13}, e_{23}, e_{0123}`. -/
noncomputable def MotorAlgebra.inverseFormula (K : Type*) [Field K] (x : MotorAlgebra K) :
    MotorAlgebra K :=
  let a := x 0 ^ 2 + x 3 ^ 2 + x 5 ^ 2 + x 6 ^ 2
  let b := 2 * (x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 4 * x 3)
  (a ^ 2)⁻¹ • (motorAlgebraReversion K x * StructAlg.equivFun.symm ![a, 0, 0, 0, 0, 0, 0, -b])

/-- The inverse `x⁻¹ := a⁻² x̃ (a - b e_{0123})` in the motor algebra over a field `F`, with `a` the
squared bulk norm and `b := 2(x_∅ x_{0123} - x_{01} x_{23} + x_{02} x_{13} - x_{03} x_{12})`: its
coordinates as rational functions of the coordinates of `x`, the formula
`MotorAlgebra.inverseFormula` at the generic element. That `x x̃ = a + b e_{0123}` is as checked
symbolically outside Lean, not in Lean. -/
noncomputable def motorAlgebraInverse (F : Type*) [Field F] :
    Fin 8 → StraightLine.Division.RatFun 8 F :=
  MotorAlgebra.inverseFormula _ (StructAlg.equivFun.symm (StraightLine.Division.vars 8 F))

end Catalogue
