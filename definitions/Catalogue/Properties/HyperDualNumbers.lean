import Catalogue.HyperDualNumbers
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the hyper-dual numbers `R[ε₁, ε₂]/(ε₁^2, ε₂^2)` that the record O000309
asserts. Elements are written in the basis `1, ε₁, ε₂, ε₁ε₂`, numbered `0, …, 3`.

* The hyper-dual numbers are a commutative ring, so they are unital, associative, and commutative
  over every commutative ring (`isUnital`, `isAssociative`, `isCommutative`).
* `ε₁ ≠ 0` and `ε₁ε₁ = 0` (`epsilon_one_mul_self`), so they are not semisimple over any field
  (`not_isSemisimple`).
* Over a field, an element `a` with `a₀ ≠ 0` has the inverse
  `a₀⁻¹ - a₀⁻²a₁ε₁ - a₀⁻²a₂ε₂ + (2a₀⁻³a₁a₂ - a₀⁻²a₃)ε₁ε₂` (`isUnit_of_ne_zero`), so the hyper-dual
  numbers are local (`isLocal`), and the linear form taking the coefficient of `ε₁ε₂` makes them
  Frobenius (`isFrobenius`). -/

namespace Catalogue

open OpenTanuki Properties

namespace HyperDualNumbers

variable {R : Type*} [CommRing R]

/-- The coordinates of a product are the record's product of the coordinates. -/
theorem equivFun_mul (x y : HyperDualNumbers R) :
    StructAlg.equivFun (x * y) = product R (StructAlg.equivFun x) (StructAlg.equivFun y) :=
  mul_eq_product x y

/-- The basis element `i` has coordinate `1` at `i` and `0` elsewhere. -/
theorem equivFun_basis (i : Fin 4) :
    StructAlg.equivFun (basis R i) = fun k => if i = k then 1 else 0 := by
  funext k
  rw [StructAlg.equivFun_apply, basis, StructAlg.basis_apply]

/-- The hyper-dual numbers are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (HyperDualNumbers R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The hyper-dual numbers are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (HyperDualNumbers R) :=
  isAssociative_iff.2 mul_assoc

/-- The hyper-dual numbers are commutative over every commutative ring. -/
theorem isCommutative (R : Type*) [CommRing R] : Properties.IsCommutative (HyperDualNumbers R) :=
  isCommutative_iff.2 mul_comm

/-- The basis element `ε₁` satisfies `ε₁ε₁ = 0`. -/
theorem epsilon_one_mul_self (R : Type*) [CommRing R] : basis R 1 * basis R 1 = 0 := by
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_basis, map_zero]
  funext k
  fin_cases k <;> simp [product]

/-- The hyper-dual numbers are not semisimple over any field. -/
theorem not_isSemisimple (K : Type*) [Field K] : ¬Properties.IsSemisimple (HyperDualNumbers K) :=
  not_isSemisimple_of_mul_self_eq_zero ((basis K).ne_zero 1) (epsilon_one_mul_self K)

/-- The coordinates of `1` are `(1, 0, 0, 0)`. -/
theorem equivFun_one : StructAlg.equivFun (1 : HyperDualNumbers R) = ![1, 0, 0, 0] :=
  rfl

/-- The vector form of the inverse of an element `a` with `a₀ ≠ 0`. -/
private theorem product_inverse {K : Type*} [Field K] (p : Fin 4 → K) (hp : p 0 ≠ 0) :
    product K p ![(p 0)⁻¹, -((p 0)⁻¹ ^ 2 * p 1), -((p 0)⁻¹ ^ 2 * p 2),
      2 * (p 0)⁻¹ ^ 3 * p 1 * p 2 - (p 0)⁻¹ ^ 2 * p 3] = ![1, 0, 0, 0] := by
  funext k
  fin_cases k <;> simp [product] <;> field_simp <;> ring

/-- Over a field, an element `a` with `a₀ ≠ 0` is a unit. -/
theorem isUnit_of_ne_zero {K : Type*} [Field K] (x : HyperDualNumbers K) (hx : x 0 ≠ 0) :
    IsUnit x := by
  refine IsUnit.of_mul_eq_one (StructAlg.equivFun.symm ![(x 0)⁻¹, -((x 0)⁻¹ ^ 2 * x 1),
    -((x 0)⁻¹ ^ 2 * x 2), 2 * (x 0)⁻¹ ^ 3 * x 1 * x 2 - (x 0)⁻¹ ^ 2 * x 3]) ?_
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_one, LinearEquiv.apply_symm_apply]
  exact product_inverse (StructAlg.equivFun x) hx

/-- The hyper-dual numbers are local over every field. -/
theorem isLocal (K : Type*) [Field K] : Properties.IsLocal (HyperDualNumbers K) := by
  have : Nontrivial (HyperDualNumbers K) := nontrivial_of_ne 0 1 fun h => by
    have := congrArg (fun z : HyperDualNumbers K => z 0) h
    exact zero_ne_one this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : x 0 = 0
  · right
    refine isUnit_of_ne_zero _ ?_
    show (1 : HyperDualNumbers K) 0 - x 0 ≠ 0
    rw [hx, sub_zero]
    exact one_ne_zero
  · exact Or.inl (isUnit_of_ne_zero x hx)

/-- The vector form of the coordinate of `ε₁ε₂` in a product with a basis element. -/
private theorem product_basis_three {K : Type*} [Field K] (p : Fin 4 → K) :
    product K p (fun k => if (3 : Fin 4) = k then 1 else 0) 3 = p 0 ∧
      product K p (fun k => if (2 : Fin 4) = k then 1 else 0) 3 = p 1 ∧
      product K p (fun k => if (1 : Fin 4) = k then 1 else 0) 3 = p 2 ∧
      product K p (fun k => if (0 : Fin 4) = k then 1 else 0) 3 = p 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [product]

/-- The hyper-dual numbers are Frobenius over every field: the coefficient of `ε₁ε₂` is a linear
form `φ` for which `(a, b) ↦ φ(ab)` is nondegenerate. -/
theorem isFrobenius (K : Type*) [Field K] : Properties.IsFrobenius K (HyperDualNumbers K) := by
  refine isFrobenius_of_left ((HyperDualNumbers.basis K).coord 3) fun x hx => ?_
  have e : ∀ j : Fin 4, (HyperDualNumbers.basis K).coord 3 (x * basis K j) =
      product K (StructAlg.equivFun x) (fun k => if j = k then 1 else 0) 3 := fun j => by
    have hr : ∀ y : HyperDualNumbers K, (HyperDualNumbers.basis K).repr y 3 = y 3 := fun y => by
      rw [HyperDualNumbers.basis, StructAlg.basis_repr]
    rw [Module.Basis.coord_apply, hr, ← StructAlg.equivFun_apply (x * _), equivFun_mul,
      equivFun_basis]
  obtain ⟨h3, h2, h1, h0⟩ := product_basis_three (StructAlg.equivFun x)
  have hx0 : x 0 = 0 := by rw [← StructAlg.equivFun_apply x, ← h3, ← e]; exact hx _
  have hx1 : x 1 = 0 := by rw [← StructAlg.equivFun_apply x, ← h2, ← e]; exact hx _
  have hx2 : x 2 = 0 := by rw [← StructAlg.equivFun_apply x, ← h1, ← e]; exact hx _
  have hx3 : x 3 = 0 := by rw [← StructAlg.equivFun_apply x, ← h0, ← e]; exact hx _
  refine StructAlg.ext fun k => ?_
  fin_cases k
  exacts [hx0, hx1, hx2, hx3]

end HyperDualNumbers

end Catalogue
