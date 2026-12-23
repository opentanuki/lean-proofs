import Catalogue.Support.Hypercomplex

/-! The hyper-dual numbers and their maps: O000309 (Hyper-dual numbers), M001042 (Hyper-dual
multiplication), M001043 (Hyper-dual squaring), and M001044 (Hyper-dual inverse).

The hyper-dual numbers `R[ε₁, ε₂]/(ε₁^2, ε₂^2)` over a commutative ring `R` are given by the
structure constants of the record's product in the basis `1, ε₁, ε₂, ε₁ε₂`:
`ab := a₀b₀ + (a₀b₁ + a₁b₀)ε₁ + (a₀b₂ + a₂b₀)ε₂ + (a₀b₃ + a₁b₂ + a₂b₁ + a₃b₀)ε₁ε₂`
(`mul_eq_product`). The product is associative and commutative with identity `1`, which makes the
hyper-dual numbers a commutative `R`-algebra. The squaring map is a polynomial in the coordinates of
its input, and the inverse is a rational map over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The product of the hyper-dual numbers on the coordinates `(a₀, a₁, a₂, a₃)` of
`a = a₀ + a₁ε₁ + a₂ε₂ + a₃ε₁ε₂`:
`ab := a₀b₀ + (a₀b₁ + a₁b₀)ε₁ + (a₀b₂ + a₂b₀)ε₂ + (a₀b₃ + a₁b₂ + a₂b₁ + a₃b₀)ε₁ε₂`. -/
def HyperDualNumbers.product (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun a b =>
    ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 2 * b 0,
      a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0])
    (fun p p' q => by ext k; fin_cases k <;> simp <;> ring)
    (fun c p q => by ext k; fin_cases k <;> simp <;> ring)
    (fun p q q' => by ext k; fin_cases k <;> simp <;> ring)
    (fun c p q => by ext k; fin_cases k <;> simp <;> ring)

/-- The structure constants of the hyper-dual numbers in the basis `1, ε₁, ε₂, ε₁ε₂`. -/
def HyperDualNumbers.tensor (R : Type*) [CommRing R] : Tensor 4 4 4 R :=
  Hypercomplex.tensorOfBilin (HyperDualNumbers.product R)

/-- The hyper-dual numbers `R[ε₁, ε₂]/(ε₁^2, ε₂^2)` over a commutative ring `R`, the tensor
product of two copies of the dual numbers, with the basis `1, ε₁, ε₂, ε₁ε₂` and
`ε₁^2 = ε₂^2 = 0`. -/
abbrev HyperDualNumbers (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (HyperDualNumbers.tensor R)

/-- The basis `1, ε₁, ε₂, ε₁ε₂` of the hyper-dual numbers. -/
noncomputable def HyperDualNumbers.basis (R : Type*) [CommRing R] :
    Basis (Fin 4) R (HyperDualNumbers R) :=
  StructAlg.basis

namespace HyperDualNumbers

variable {R : Type*} [CommRing R]

/-- The product of the hyper-dual numbers is the record's product. -/
theorem mul_eq_product (x y : HyperDualNumbers R) : x * y = product R x y :=
  Hypercomplex.mul_eq_bilin _ x y

/-- The identity `1`. -/
def identity (R : Type*) [CommRing R] : HyperDualNumbers R :=
  ![1, 0, 0, 0]

private theorem product_one_left (x : Fin 4 → R) : product R ![1, 0, 0, 0] x = x := by
  funext k; fin_cases k <;> simp [product]

private theorem product_one_right (x : Fin 4 → R) : product R x ![1, 0, 0, 0] = x := by
  funext k; fin_cases k <;> simp [product]

private theorem product_assoc (x y z : Fin 4 → R) :
    product R (product R x y) z = product R x (product R y z) := by
  funext k; fin_cases k <;> simp [product] <;> ring

private theorem product_comm (x y : Fin 4 → R) : product R x y = product R y x := by
  funext k; fin_cases k <;> simp [product] <;> ring

/-- The element `1` is a left identity. -/
theorem one_mul' (x : HyperDualNumbers R) : identity R * x = x :=
  (mul_eq_product _ _).trans (product_one_left x)

/-- The element `1` is a right identity. -/
theorem mul_one' (x : HyperDualNumbers R) : x * identity R = x :=
  (mul_eq_product _ _).trans (product_one_right x)

/-- The product is associative. -/
theorem mul_assoc' (x y z : HyperDualNumbers R) : x * y * z = x * (y * z) :=
  (mul_eq_product _ _).trans <| (congrArg (fun w => product R w z) (mul_eq_product x y)).trans <|
    (product_assoc x y z).trans <|
      (congrArg (fun w => product R x w) (mul_eq_product y z).symm).trans (mul_eq_product _ _).symm

/-- The product is commutative. -/
theorem mul_comm' (x y : HyperDualNumbers R) : x * y = y * x :=
  (mul_eq_product _ _).trans <| (product_comm x y).trans (mul_eq_product _ _).symm

end HyperDualNumbers

/-- The hyper-dual numbers are a commutative ring with identity `1`. -/
noncomputable instance HyperDualNumbers.instCommRing (R : Type*) [CommRing R] :
    CommRing (HyperDualNumbers R) :=
  { StructAlg.ring (HyperDualNumbers.identity R) HyperDualNumbers.one_mul'
      HyperDualNumbers.mul_one' HyperDualNumbers.mul_assoc' with
    mul_comm := HyperDualNumbers.mul_comm' }

/-- The hyper-dual numbers are a commutative `R`-algebra. -/
noncomputable instance HyperDualNumbers.instAlgebra (R : Type*) [CommRing R] :
    Algebra R (HyperDualNumbers R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Hyper-dual multiplication, the bilinear map `(a, b) ↦ ab`. -/
noncomputable def hyperDualMultiplication (R : Type*) [CommRing R] :
    HyperDualNumbers R →ₗ[R] HyperDualNumbers R →ₗ[R] HyperDualNumbers R :=
  LinearMap.mul R (HyperDualNumbers R)

/-- Hyper-dual squaring `a ↦ a^2 := aa`: the coordinates of `a^2` in the basis `1, ε₁, ε₂, ε₁ε₂`
as polynomials in the coordinates of `a`. -/
noncomputable def hyperDualSquaring (R : Type*) [CommRing R] : Fin 4 → MvPolynomial (Fin 4) R :=
  diagonalPolynomial (HyperDualNumbers.basis R) (HyperDualNumbers.basis R)
    (LinearMap.mul R (HyperDualNumbers R))

/-- The hyper-dual inverse
`a⁻¹ := a₀⁻¹ - a₀⁻²a₁ε₁ - a₀⁻²a₂ε₂ + (2a₀⁻³a₁a₂ - a₀⁻²a₃)ε₁ε₂`, as rational functions of the
coordinates `a₀, a₁, a₂, a₃` of `a` over a field `F`. -/
noncomputable def hyperDualInverse (F : Type*) [Field F] :
    Fin 4 → StraightLine.Division.RatFun 4 F :=
  let a := StraightLine.Division.vars 4 F
  ![(a 0)⁻¹, -((a 0)⁻¹ ^ 2 * a 1), -((a 0)⁻¹ ^ 2 * a 2),
    2 * (a 0)⁻¹ ^ 3 * a 1 * a 2 - (a 0)⁻¹ ^ 2 * a 3]

end Catalogue
