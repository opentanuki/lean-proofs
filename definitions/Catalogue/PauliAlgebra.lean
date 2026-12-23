import Catalogue.Maps.CliffordOuterProduct
import Catalogue.Maps.CliffordInnerProduct
import Catalogue.Maps.CliffordConjugation
import Catalogue.Maps.CliffordGradeInvolution
import Catalogue.Maps.CliffordRotorSandwichProduct
import Catalogue.Maps.CliffordSquaredNorm

/-! The Pauli algebra and its maps: O000342 (Pauli algebra), M001216 (Pauli algebra product),
M001217 (Pauli algebra squaring), M001218 (Pauli algebra reversion), M001219 (Pauli algebra outer
product), M001220 (Pauli algebra inner product), M001221 (Pauli algebra rotor sandwich product),
M001610 (Pauli algebra squared norm), and M001611 (Pauli algebra inverse).

The Pauli algebra is the Clifford algebra `Cl_{3,0}(R)` of `Catalogue.CliffordAlgebras`, with the
same basis of blades `1, e_1, e_2, e_{12}, e_3, e_{13}, e_{23}, e_{123}`; its structure constants
are `e_S e_T = (-1)^N(S, T) e_{S △ T}`, those of the Clifford algebra whose three generators square
to `1` (`PauliAlgebra.structureTensor_basis`). Its maps are those of `Cl_{3,0}(R)`. The rotor
sandwich product takes an even element by its coordinates in `1, e_{12}, e_{13}, e_{23}` and a
vector by its coordinates in `e_1, e_2, e_3`, and the inverse, over a field, is the record's
formula `D(x)⁻¹ x̄ x̂ x̃` applied to the generic element. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The Pauli algebra `Cl_{3,0}(R)` over a commutative ring `R`, the Clifford algebra of Euclidean
three-space: the free `R`-module with basis the blades `e_S`, `S ⊆ {1, 2, 3}`, and the product
`e_S e_T := (-1)^N(S, T) e_{S △ T}`. -/
abbrev PauliAlgebra (R : Type*) [CommRing R] : Type _ :=
  CliffordAlgebras 3 0 R

/-- The basis `1, e_1, e_2, e_{12}, e_3, e_{13}, e_{23}, e_{123}` of the Pauli algebra, the blades
`e_S` in the order of `∑ s ∈ S, 2^(s-1)`. -/
noncomputable def PauliAlgebra.basis (R : Type*) [CommRing R] : Basis (Fin 8) R (PauliAlgebra R) :=
  CliffordAlgebras.basis 3 0 R

/-- The structure constants of the Pauli algebra in its basis of blades are those of the Clifford
algebra whose three generators square to `1`: `e_S e_T = (-1)^N(S, T) e_{S △ T}`. -/
theorem PauliAlgebra.structureTensor_basis (R : Type*) [CommRing R] :
    structureTensor (PauliAlgebra.basis R) = Blade.tensor fun _ : Fin 3 => (1 : R) := by
  rw [PauliAlgebra.basis, CliffordAlgebras.structureTensor_basis',
    CliffordAlgebras.tensor_eq_blade]
  congr 1
  funext i
  have := i.2
  simp only [show ¬ 3 ≤ (i : ℕ) by omega, ↓reduceIte]

/-- The product of the Pauli algebra, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_U := ∑_{S △ T = U} (-1)^N(S, T) x_S y_T`. -/
noncomputable def pauliAlgebraProduct (R : Type*) [CommRing R] :
    PauliAlgebra R →ₗ[R] PauliAlgebra R →ₗ[R] PauliAlgebra R :=
  LinearMap.mul R (PauliAlgebra R)

/-- Squaring in the Pauli algebra, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of
blades as polynomials in the coordinates of `x`. -/
noncomputable def pauliAlgebraSquaring (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin 8) R :=
  diagonalPolynomial (PauliAlgebra.basis R) (PauliAlgebra.basis R)
    (LinearMap.mul R (PauliAlgebra R))

/-- The reversion `x̃ := ∑_S (-1)^(|S|(|S|-1)/2) x_S e_S` of the Pauli algebra, the reversion of
`Cl_{3,0}(R)`, which keeps `x_∅` and the vector coordinates `x_1, x_2, x_3` and negates
`x_{12}, x_{13}, x_{23}`, and `x_{123}`. -/
noncomputable def pauliAlgebraReversion (R : Type*) [CommRing R] :
    PauliAlgebra R →ₗ[R] PauliAlgebra R :=
  cliffordReversion 3 0 R

/-- The outer product of the Pauli algebra, with coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T`: the outer product of `Cl_{3,0}(R)`. -/
noncomputable def pauliAlgebraOuterProduct (R : Type*) [CommRing R] :
    PauliAlgebra R →ₗ[R] PauliAlgebra R →ₗ[R] PauliAlgebra R :=
  cliffordOuterProduct 3 0 R

/-- The inner product of the Pauli algebra, with coordinates
`z_U := ∑_{S △ T = U, S ⊆ T or T ⊆ S} (-1)^N(S, T) x_S y_T`: the inner product of
`Cl_{3,0}(R)`. -/
noncomputable def pauliAlgebraInnerProduct (R : Type*) [CommRing R] :
    PauliAlgebra R →ₗ[R] PauliAlgebra R →ₗ[R] PauliAlgebra R :=
  cliffordInnerProduct 3 0 R

/-- The rotor sandwich product `w := V v Ṽ` of the Pauli algebra for an even element
`V = a + b e_{12} + c e_{13} + d e_{23}` and a vector `v = v_1 e_1 + v_2 e_2 + v_3 e_3`: the
coordinates in `e_1, e_2, e_3` of the part of grade one `⟨V v Ṽ⟩_1`, as polynomials in
`a, b, c, d, v_1, v_2, v_3`, the rotor sandwich product of `Cl_{3,0}(R)`. The definition keeps the
part of grade one; that the other parts of `V v Ṽ` vanish is as checked symbolically outside Lean,
not in Lean. -/
noncomputable def pauliAlgebraRotorSandwichProduct (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial (Fin 7) R :=
  cliffordRotorSandwichProduct 3 0 R

/-- The squared norm `N(x) := ⟨x x̃⟩_0 = ∑_S x_S^2` of the Pauli algebra, as a polynomial in the
coordinates of `x`: the squared norm of `Cl_{3,0}(R)`. -/
noncomputable def pauliAlgebraSquaredNorm (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin 8) R :=
  cliffordSquaredNorm 3 0 R

/-- The inverse formula of the Pauli algebra over a field `K`: `D(x)⁻¹ x̄ x̂ x̃`, where `x̄`, `x̂`,
and `x̃` are the Clifford conjugate, grade involution, and reversion of `x`, and `D(x)` is the
coefficient of `1` in `x x̄ x̂ x̃`. -/
noncomputable def PauliAlgebra.inverseFormula (K : Type*) [Field K] (x : PauliAlgebra K) :
    PauliAlgebra K :=
  let y := cliffordConjugation 3 0 K x * cliffordGradeInvolution 3 0 K x * cliffordReversion 3 0 K x
  ((x * y) 0)⁻¹ • y

/-- The inverse `x⁻¹ := D(x)⁻¹ x̄ x̂ x̃` in the Pauli algebra over a field `F`, where `D(x)` is the
coefficient of `1` in `x x̄ x̂ x̃`: its coordinates as rational functions of the coordinates of `x`,
the formula `PauliAlgebra.inverseFormula` at the generic element. That `x x̄ x̂ x̃` has no other
part is as checked symbolically outside Lean, not in Lean. -/
noncomputable def pauliAlgebraInverse (F : Type*) [Field F] :
    Fin 8 → StraightLine.Division.RatFun 8 F :=
  PauliAlgebra.inverseFormula _ (StructAlg.equivFun.symm (StraightLine.Division.vars 8 F))

end Catalogue
