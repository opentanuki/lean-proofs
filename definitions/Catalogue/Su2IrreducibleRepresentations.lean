import Catalogue.Basic
import OpenTanuki.RepresentationTheory.CondonShortley
import OpenTanuki.RepresentationTheory.SO3Decomposition

/-! Lean definitions of the record O001051 (irreducible representations of SU(2)) and of its maps
M003403 (Clebsch-Gordan tensor of SU(2)), M003404 (Condon-Shortley Clebsch-Gordan tensor of SU(2)),
and M003406 (Clebsch-Gordan decomposition of binary forms). -/

namespace Catalogue

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial Module LieAlgebra.SpecialLinear
open scoped TensorProduct DirectSum

/-- The irreducible representation of SU(2) of spin `n/2` over a field `K`: the binary forms of
degree `n` in `x` and `y`, on which `2 × 2` matrices act by the substitution
`(x, y) ↦ (x, y) g` and sl₂ by `e = x∂_y`, `f = y∂_x`, `h = x∂_x - y∂_y`. -/
abbrev Su2IrreducibleRepresentations (K : Type*) [Field K] (n : ℕ) : Type _ :=
  SU2Rep K n

/-- The basis of monomials `x^a y^(n-a)`, `a = 0, …, n`, of the binary forms of degree `n`. -/
noncomputable def Su2IrreducibleRepresentations.basis (K : Type*) [Field K] (n : ℕ) :
    Basis (Fin (n + 1)) K (Su2IrreducibleRepresentations K n) :=
  SU2Rep.monomialBasis K n

/-- The Clebsch-Gordan tensor of SU(2) for binary forms of degrees `a, b, c`: the sl₂-equivariant
bilinear map whose coefficients in the monomial bases are integers of greatest common divisor one
with a positive first nonzero coefficient, when `c = a + b - 2r` with `r ≤ min a b`, and zero
otherwise. -/
noncomputable def su2ClebschGordanTensor (K : Type*) [Field K] [CharZero K] (a b c : ℕ) :
    Su2IrreducibleRepresentations K a →ₗ[K] Su2IrreducibleRepresentations K b →ₗ[K]
      Su2IrreducibleRepresentations K c :=
  OpenTanuki.RepresentationTheory.tensorBilin (SU2Rep.monomialBasis K a)
    (SU2Rep.monomialBasis K b) (SU2Rep.monomialBasis K c)
    (SO3Rep.castTensor K (clebschGordanSU2 a b c))

/-- The Condon-Shortley Clebsch-Gordan tensor of SU(2) for doubled spins `a, b, c`, in the
coordinates of the bases `|j, μ⟩` ordered by `μ = -j, …, j`, with the coefficients
`⟨j₁ μ₁; j₂ μ₂ | J M⟩` of Racah's formula. -/
noncomputable def su2CondonShortleyClebschGordanTensor (a b c : ℕ) :
    (Fin (a + 1) → ℝ) →ₗ[ℝ] (Fin (b + 1) → ℝ) →ₗ[ℝ] (Fin (c + 1) → ℝ) :=
  Catalogue.tensorBilin (condonShortley a b c)

/-- The Clebsch-Gordan decomposition of binary forms: the bilinear map that sends two binary forms
of degrees `a` and `b` to their transvectants `(f, g)ᵣ` of degrees `a + b - 2r`,
`r = 0, …, min a b`. -/
noncomputable def su2TensorProductDecomposition (K : Type*) [Field K] (a b : ℕ) :
    Su2IrreducibleRepresentations K a →ₗ[K] Su2IrreducibleRepresentations K b →ₗ[K]
      ⨁ r : Fin (min a b + 1), Su2IrreducibleRepresentations K (a + b - 2 * r) :=
  TensorProduct.curry (SU2Rep.transvectantSum K a b).toLinearMap

end Catalogue
