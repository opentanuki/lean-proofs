import Catalogue.Basic

/-! The associator of an algebra and the coordinates of a product, shared by the support modules
of the Jordan and genetic algebras, of the nilpotent Lie, Leibniz, Zinbiel, pre-Lie and Novikov
algebras, and of the polynomial quotients and fields of cryptography.

* `associatorMap R A` is the associator `(x, y, z) ↦ (xy)z - x(yz)` of an algebra `A` over `R`, a
  trilinear map, and `associatorMap_apply` gives its value.
* `repr_mul` gives the coordinates of a product in a basis `b` through the structure tensor of
  `b`. -/

namespace Catalogue

open OpenTanuki Finset Module

section Maps

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- The associator of an algebra `A`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def associatorMap : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compr₂ (LinearMap.mul R A) -
    (LinearMap.llcomp R A A A ∘ₗ LinearMap.mul R A).compl₂ (LinearMap.mul R A)

variable {R A}

/-- The value of the associator map is `(xy)z - x(yz)`. -/
@[simp] theorem associatorMap_apply (x y z : A) :
    associatorMap R A x y z = x * y * z - x * (y * z) := rfl

end Maps

/-- The coordinates of a product in a basis `b` are given by the structure tensor of `b`:
`b.repr (x * y) k = ∑ i j, structureTensor b i j k * b.repr x i * b.repr y j`. -/
theorem repr_mul {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {d : ℕ} (b : Basis (Fin d) R A) (x y : A)
    (k : Fin d) :
    b.repr (x * y) k = ∑ i, ∑ j, structureTensor b i j k * b.repr x i * b.repr y j := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    structureTensor_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Catalogue
