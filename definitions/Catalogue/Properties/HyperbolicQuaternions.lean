import Catalogue.HyperbolicQuaternions
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the hyperbolic quaternions that the record O000313 asserts. Elements are
written in the basis `1, i, j, k`, numbered `0, …, 3`, and identities between products are checked
on coordinates, where the product is the record's
`(a + u)(b + v) := (ab + u ⬝ᵥ v) + (av + bu + u ⨯₃ v)`.

* The hyperbolic quaternions are unital, with identity `1` (`isUnital`), flexible over every
  commutative ring, since `(xy)x - x(yx)` vanishes as a polynomial identity (`isFlexible`), and
  every element satisfies `x x = 2a x - N(x) 1` for `x = a + u` and `N(x) := a^2 - u ⬝ᵥ u`
  (`mul_self_eq`), so they are power-associative (`isPowerAssociative`).
* Every coordinate of the commutator `xy - yx` and of the associator `(xy)z - x(yz)` is a multiple
  of `2`, so the hyperbolic quaternions are commutative, associative, and therefore alternative when
  `2 = 0` (`isCommutative_of_two_eq_zero`, `isAssociative_of_two_eq_zero`,
  `isAlternative_of_two_eq_zero`).
* `ij - ji = 2k`, `(ij)j - i(jj) = -2i`, `(ii)j - i(ij) = 2j`, and `(1 + i)(1 - i) = 0`
  (`commutator_witness`, `associator_witness`, `alternative_witness`, `zero_divisors`), so when
  `2 ≠ 0` they are neither commutative, associative, nor alternative (`not_isCommutative`,
  `not_isAssociative`, `not_isAlternative`), and they are not a division algebra over any
  commutative ring (`not_isDivisionAlgebra`). -/

namespace Catalogue

open OpenTanuki Properties Matrix

namespace HyperbolicQuaternions

variable {R : Type*} [CommRing R]

/-- The coordinates of a product are the record's product of the coordinates. -/
theorem equivFun_mul (x y : HyperbolicQuaternions R) :
    StructAlg.equivFun (x * y) = product R (StructAlg.equivFun x) (StructAlg.equivFun y) :=
  mul_eq_product x y

/-- The basis element `i` has coordinate `1` at `i` and `0` elsewhere. -/
theorem equivFun_basis (i : Fin 4) :
    StructAlg.equivFun (basis R i) = fun k => if i = k then 1 else 0 := by
  funext k
  rw [StructAlg.equivFun_apply, basis, StructAlg.basis_apply]

/-- The vector `(1, 0, 0, 0)` of the identity is a two-sided identity for the product. -/
private theorem product_one (p : Fin 4 → R) :
    product R (fun k => if (0 : Fin 4) = k then 1 else 0) p = p ∧
      product R p (fun k => if (0 : Fin 4) = k then 1 else 0) = p := by
  constructor <;> funext k <;> fin_cases k <;>
    simp [product, cross_apply, dotProduct, Fin.sum_univ_three]

/-- The hyperbolic quaternions are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (HyperbolicQuaternions R) := by
  refine ⟨⟨basis R 0, fun x => ⟨StructAlg.equivFun.injective ?_, StructAlg.equivFun.injective ?_⟩⟩⟩
  · rw [equivFun_mul, equivFun_basis]
    exact (product_one _).1
  · rw [equivFun_mul, equivFun_basis]
    exact (product_one _).2

/-- The vector form of the flexible law. -/
private theorem product_flexible (p q : Fin 4 → R) :
    product R (product R p q) p = product R p (product R q p) := by
  funext k
  fin_cases k <;> simp [product, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The hyperbolic quaternions are flexible over every commutative ring. -/
theorem isFlexible (R : Type*) [CommRing R] : Properties.IsFlexible (HyperbolicQuaternions R) := by
  intro x y
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_mul, equivFun_mul, equivFun_mul]
  exact product_flexible _ _

/-- The vector form of `x x = 2a x - N(x) 1`. -/
private theorem product_self (p : Fin 4 → R) :
    product R p p = (2 * p 0) • p -
      (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2) • fun k => if (0 : Fin 4) = k then 1 else 0 := by
  funext k
  fin_cases k <;> simp [product, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Every hyperbolic quaternion `x = a + bi + cj + dk` satisfies `x x = 2a x - N(x) 1` with
`N(x) := a^2 - b^2 - c^2 - d^2`. -/
theorem mul_self_eq (x : HyperbolicQuaternions R) :
    x * x = (2 * x 0) • x - (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) • basis R 0 := by
  apply StructAlg.equivFun.injective
  rw [map_sub, map_smul, map_smul, equivFun_mul, equivFun_basis]
  exact product_self _

/-- The hyperbolic quaternions are power-associative over every commutative ring. -/
theorem isPowerAssociative (R : Type*) [CommRing R] :
    Properties.IsPowerAssociative (HyperbolicQuaternions R) := by
  refine isPowerAssociative_of_mul_self_eq (R := R) (basis R 0) (fun x => ⟨?_, ?_⟩) (fun x => ?_)
  · apply StructAlg.equivFun.injective
    rw [equivFun_mul, equivFun_basis]
    exact (product_one _).1
  · apply StructAlg.equivFun.injective
    rw [equivFun_mul, equivFun_basis]
    exact (product_one _).2
  · exact ⟨2 * x 0, -(x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2), by
      rw [mul_self_eq, neg_smul, sub_eq_add_neg]⟩

/-- The vector form of commutativity when `2 = 0`. -/
private theorem product_comm (h2 : (2 : R) = 0) (p q : Fin 4 → R) :
    product R p q = product R q p := by
  funext k
  fin_cases k <;> simp [product, cross_apply, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination (p 2 * q 3 - p 3 * q 2) * h2
  · linear_combination (-p 1 * q 3 + p 3 * q 1) * h2
  · linear_combination (p 1 * q 2 - p 2 * q 1) * h2

/-- The hyperbolic quaternions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero (h2 : (2 : R) = 0) :
    Properties.IsCommutative (HyperbolicQuaternions R) := by
  rw [isCommutative_iff]
  intro x y
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_mul]
  exact product_comm h2 _ _

/-- The vector form of associativity when `2 = 0`. -/
private theorem product_assoc (h2 : (2 : R) = 0) (p q r : Fin 4 → R) :
    product R (product R p q) r = product R p (product R q r) := by
  funext k
  fin_cases k <;> simp [product, cross_apply, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination (-p 1 * q 2 * r 2 - p 1 * q 3 * r 3 + p 2 * q 2 * r 1 + p 3 * q 3 * r 1) * h2
  · linear_combination (p 1 * q 1 * r 2 - p 2 * q 1 * r 1 - p 2 * q 3 * r 3 + p 3 * q 3 * r 2) * h2
  · linear_combination (p 1 * q 1 * r 3 + p 2 * q 2 * r 3 - p 3 * q 1 * r 1 - p 3 * q 2 * r 2) * h2

/-- The hyperbolic quaternions are associative over a commutative ring in which `2 = 0`. -/
theorem isAssociative_of_two_eq_zero (h2 : (2 : R) = 0) :
    Properties.IsAssociative (HyperbolicQuaternions R) := by
  rw [isAssociative_iff]
  intro x y z
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_mul, equivFun_mul, equivFun_mul]
  exact product_assoc h2 _ _ _

/-- The hyperbolic quaternions are alternative over a commutative ring in which `2 = 0`. -/
theorem isAlternative_of_two_eq_zero (h2 : (2 : R) = 0) :
    Properties.IsAlternative (HyperbolicQuaternions R) :=
  (isAssociative_of_two_eq_zero h2).isAlternative

/-- In the hyperbolic quaternions over a commutative ring, the commutator `ij - ji` is `2k`. -/
theorem commutator_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 2 - basis R 2 * basis R 1 = (2 : R) • basis R 3 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product, cross_apply, dotProduct, Fin.sum_univ_three]

/-- In the hyperbolic quaternions over a commutative ring, the associator `(ij)j - i(jj)` is
`-2i`. -/
theorem associator_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 2 * basis R 2 - basis R 1 * (basis R 2 * basis R 2) =
      (-2 : R) • basis R 1 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product, cross_apply, dotProduct, Fin.sum_univ_three]

/-- In the hyperbolic quaternions over a commutative ring, the left associator `(ii)j - i(ij)` is
`2j`. -/
theorem alternative_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 1 * basis R 2 - basis R 1 * (basis R 1 * basis R 2) =
      (2 : R) • basis R 2 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product, cross_apply, dotProduct, Fin.sum_univ_three]

/-- In the hyperbolic quaternions over a commutative ring, `(1 + i)(1 - i) = 0`. -/
theorem zero_divisors (R : Type*) [CommRing R] :
    (basis R 0 + basis R 1) * (basis R 0 - basis R 1) = 0 := by
  apply StructAlg.equivFun.injective
  simp only [map_add, map_sub, map_zero, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product, cross_apply, dotProduct, Fin.sum_univ_three]

/-- The coordinate `k` of a basis element is `1` at `k` and `0` elsewhere. -/
private theorem basis_apply (i k : Fin 4) : basis R i k = if i = k then 1 else 0 :=
  StructAlg.basis_apply i k

/-- The hyperbolic quaternions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (HyperbolicQuaternions R) := by
  intro h
  have hw := commutator_witness R
  rw [isCommutative_iff.1 h, sub_self] at hw
  have h3 := congrArg (fun v : HyperbolicQuaternions R => v 3) hw
  simp [basis_apply] at h3
  exact h2 h3.symm

/-- The hyperbolic quaternions are not associative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isAssociative (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAssociative (HyperbolicQuaternions R) := by
  intro h
  have hw := associator_witness R
  rw [isAssociative_iff.1 h, sub_self] at hw
  have h1 := congrArg (fun v : HyperbolicQuaternions R => v 1) hw
  simp [basis_apply] at h1
  exact h2 h1

/-- The hyperbolic quaternions are not alternative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isAlternative (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAlternative (HyperbolicQuaternions R) := by
  intro h
  have hw := alternative_witness R
  rw [(h _ _).1, sub_self] at hw
  have h1 := congrArg (fun v : HyperbolicQuaternions R => v 2) hw
  simp [basis_apply] at h1
  exact h2 h1.symm

/-- The hyperbolic quaternions are not a division algebra over any commutative ring, in particular
over the real numbers. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (HyperbolicQuaternions R) := by
  intro h
  have : Nontrivial (HyperbolicQuaternions R) := h.1
  have : Nontrivial R := Module.nontrivial R (HyperbolicQuaternions R)
  refine not_isDivisionAlgebra_of_mul_eq_zero (fun h0 => ?_) (fun h0 => ?_) (zero_divisors R) h
  · have := congrArg (fun v : HyperbolicQuaternions R => v 0) h0
    simp [basis_apply] at this
  · have := congrArg (fun v : HyperbolicQuaternions R => v 0) h0
    simp [basis_apply] at this

end HyperbolicQuaternions

end Catalogue
