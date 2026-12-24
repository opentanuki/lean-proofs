import Catalogue.Basic
import OpenTanuki.RepresentationTheory.CondonShortley
import OpenTanuki.RepresentationTheory.SO3Decomposition

/-! Lean definitions of the record O001050 (irreducible representations of SO(3)) and of its maps
M003400 (Clebsch-Gordan tensor of SO(3)), M003401 (Condon-Shortley Clebsch-Gordan tensor of SO(3)),
M003402 (real orthonormal Clebsch-Gordan tensor of SO(3)), M003405 (Clebsch-Gordan decomposition
of SO(3) tensor products), M003407 (Gaunt product of spherical harmonics), and M003410 (real
spherical harmonics of degree `l`). -/

namespace Catalogue

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial Module
open scoped TensorProduct DirectSum

/-- The irreducible representation `V_l` of SO(3) over a field `K`: the harmonic homogeneous
polynomials of degree `l` in `x, y, z`, on which `SO(3, K)` acts by `(g·p)(v) = p(g⁻¹v)` and
so(3) by the vector fields of skew-symmetric matrices. -/
abbrev So3IrreducibleRepresentations (K : Type*) [Field K] (l : ℕ) : Type _ :=
  SO3Rep K l

/-- The basis of real solid harmonics `Y_{l,μ}`, `μ = -l, …, l`, of `V_l` over a field of
characteristic zero, with rational coefficients. -/
noncomputable def So3IrreducibleRepresentations.basis (K : Type*) [Field K] [CharZero K] (l : ℕ) :
    Basis (Fin (2 * l + 1)) K (So3IrreducibleRepresentations K l) :=
  SO3Rep.basis K l

/-- The Clebsch-Gordan tensor of SO(3), `V_l × V_m → V_k`: the so(3)-equivariant bilinear map
whose coefficients in the bases of real solid harmonics are integers of greatest common divisor
one with a positive first nonzero coefficient, under the triangle condition, and zero otherwise. -/
noncomputable def so3ClebschGordanTensor (K : Type*) [Field K] [CharZero K] (l m k : ℕ) :
    So3IrreducibleRepresentations K l →ₗ[K] So3IrreducibleRepresentations K m →ₗ[K]
      So3IrreducibleRepresentations K k :=
  SO3Rep.cgBilin K l m k

/-- The Condon-Shortley Clebsch-Gordan tensor of SO(3) over `ℂ`, in the coordinates of the bases
`|l, μ⟩` ordered by `μ = -l, …, l`, with the coefficients `⟨l μ₁; m μ₂ | k M⟩` of Racah's
formula. -/
noncomputable def so3CondonShortleyClebschGordanTensor (l m k : ℕ) :
    (Fin (2 * l + 1) → ℂ) →ₗ[ℂ] (Fin (2 * m + 1) → ℂ) →ₗ[ℂ] (Fin (2 * k + 1) → ℂ) :=
  Catalogue.tensorBilin fun i j o => (CondonShortley.condonShortleySO3 l m k i j o : ℂ)

/-- The real orthonormal Clebsch-Gordan tensor of SO(3), in the coordinates of the orthonormal
bases `Y_{l,μ} / √w_{l,|μ|}` of scaled real solid harmonics, scaled to unit Frobenius norm. -/
noncomputable def so3RealClebschGordanTensor (l m k : ℕ) :
    (Fin (2 * l + 1) → ℝ) →ₗ[ℝ] (Fin (2 * m + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ) :=
  Catalogue.tensorBilin (SO3Rep.realClebschGordan l m k)

/-- The Clebsch-Gordan decomposition of `V_l ⊗ V_m`: the bilinear map into the direct sum of the
`V_(l+m-r)`, `r = 0, …, 2 min l m`, whose components are the Clebsch-Gordan tensors of SO(3). -/
noncomputable def so3TensorProductDecomposition (K : Type*) [Field K] [CharZero K] (l m : ℕ) :
    So3IrreducibleRepresentations K l →ₗ[K] So3IrreducibleRepresentations K m →ₗ[K]
      ⨁ r : Fin (2 * min l m + 1), So3IrreducibleRepresentations K (l + m - r) :=
  TensorProduct.curry (SO3Rep.cgSum K l m).toLinearMap

/-- The Gaunt product `V_l × V_m → V_k`: the product of two harmonic polynomials restricted to the
unit sphere and projected onto the harmonics of degree `k`, with coefficient `G(i, j, o) / w(k, o)`
in the bases of real solid harmonics, where `G(i, j, o)` is the sphere mean of `Yᵢ Yⱼ Yₒ` and
`w(k, o)` is the sphere mean of `Yₒ²`. -/
noncomputable def gauntProduct (K : Type*) [Field K] [CharZero K] (l m k : ℕ) :
    So3IrreducibleRepresentations K l →ₗ[K] So3IrreducibleRepresentations K m →ₗ[K]
      So3IrreducibleRepresentations K k :=
  OpenTanuki.RepresentationTheory.tensorBilin (SO3Rep.basis K l) (SO3Rep.basis K m)
    (SO3Rep.basis K k)
    (SO3Rep.castTensor K fun i j o => SO3Rep.gaunt l m k i j o / SO3Rep.weight k o)

/-- The real spherical harmonics of degree `l`: the polynomial map `K³ → K^(2l+1)` that evaluates
the real solid harmonics `Y_{l,μ}`, `μ = -l, …, l`, at a point `(x, y, z)`. -/
noncomputable def realSphericalHarmonics (K : Type*) [Field K] [CharZero K] (l : ℕ) :
    Fin (2 * l + 1) → MvPolynomial (Fin 3) K :=
  fun i => solidHarmonic l i

end Catalogue
