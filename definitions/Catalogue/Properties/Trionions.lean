import Catalogue.Trionions
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the trionions that the record O000014 asserts. Elements are written in the
basis `1, U, V`, numbered `0, 1, 2`, and identities between products are checked on coordinates,
where `U^2 = -6`, `V^2 = -2`, `UV = -2U`, and `VU = 2U`.

* The trionions are unital, with identity `1` (`isUnital`), and every element satisfies
  `x x = 2a x - N(x) 1` for `x = a + bU + cV` and `N(x) := a^2 + 6b^2 + 2c^2` (`mul_self_eq`), so
  they are power-associative (`isPowerAssociative`).
* Every coordinate of the commutator `xy - yx` is a multiple of `4` and every coordinate of the
  associator `(xy)z - x(yz)` a multiple of `6`, so the trionions are commutative when `2 = 0`
  (`isCommutative_of_two_eq_zero`) and associative when `6 = 0`
  (`isAssociative_of_six_eq_zero`), in particular when `2 = 0` or `3 = 0`
  (`isAssociative_of_two_eq_zero`, `isAssociative_of_three_eq_zero`).
* `UV - VU = -4U`, `(UU)V - U(UV) = -12 - 6V`, `(UV)U - U(VU) = 24`, and `(V - 2)U = 0`
  (`commutator_witness`, `alternative_witness`, `flexible_witness`, `zero_divisors`). So the
  trionions are not commutative when `4 ≠ 0` (`not_isCommutative`), not alternative when `6 ≠ 0`
  (`not_isAlternative`), and not flexible when `24 ≠ 0` (`not_isFlexible`), which covers every
  field whose characteristic is neither `2` nor `3`, and they are not a division algebra over any
  commutative ring (`not_isDivisionAlgebra`); the record proves the last claim over the real
  numbers by Hopf's theorem, while the zero divisors `V - 2` and `U` give it over every ring. -/

namespace Catalogue

open OpenTanuki Properties

namespace Trionions

variable {R : Type*} [CommRing R]

/-- The coordinates of a product are the record's product of the coordinates. -/
theorem equivFun_mul (x y : Trionions R) :
    StructAlg.equivFun (x * y) = product R (StructAlg.equivFun x) (StructAlg.equivFun y) :=
  mul_eq_product x y

/-- The basis element `i` has coordinate `1` at `i` and `0` elsewhere. -/
theorem equivFun_basis (i : Fin 3) :
    StructAlg.equivFun (basis R i) = fun k => if i = k then 1 else 0 := by
  funext k
  rw [StructAlg.equivFun_apply, basis, StructAlg.basis_apply]

/-- The vector `(1, 0, 0)` of the identity is a two-sided identity for the product. -/
private theorem product_one (p : Fin 3 → R) :
    product R (fun k => if (0 : Fin 3) = k then 1 else 0) p = p ∧
      product R p (fun k => if (0 : Fin 3) = k then 1 else 0) = p := by
  constructor <;> funext k <;> fin_cases k <;> simp [product]

/-- The vector form of `x x = 2a x - N(x) 1`. -/
private theorem product_self (p : Fin 3 → R) :
    product R p p = (2 * p 0) • p -
      (p 0 ^ 2 + 6 * p 1 ^ 2 + 2 * p 2 ^ 2) • fun k => if (0 : Fin 3) = k then 1 else 0 := by
  funext k
  fin_cases k <;> simp [product] <;> ring

/-- The trionions are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (Trionions R) := by
  refine ⟨⟨basis R 0, fun x => ⟨StructAlg.equivFun.injective ?_, StructAlg.equivFun.injective ?_⟩⟩⟩
  · rw [equivFun_mul, equivFun_basis]
    exact (product_one _).1
  · rw [equivFun_mul, equivFun_basis]
    exact (product_one _).2

/-- Every trionion `x = a + bU + cV` satisfies `x x = 2a x - N(x) 1` with
`N(x) := a^2 + 6b^2 + 2c^2`. -/
theorem mul_self_eq (x : Trionions R) :
    x * x = (2 * x 0) • x - (x 0 ^ 2 + 6 * x 1 ^ 2 + 2 * x 2 ^ 2) • basis R 0 := by
  apply StructAlg.equivFun.injective
  rw [map_sub, map_smul, map_smul, equivFun_mul, equivFun_basis]
  exact product_self _

/-- The trionions are power-associative over every commutative ring. -/
theorem isPowerAssociative (R : Type*) [CommRing R] :
    Properties.IsPowerAssociative (Trionions R) := by
  refine isPowerAssociative_of_mul_self_eq (R := R) (basis R 0) (fun x => ⟨?_, ?_⟩) (fun x => ?_)
  · apply StructAlg.equivFun.injective
    rw [equivFun_mul, equivFun_basis]
    exact (product_one _).1
  · apply StructAlg.equivFun.injective
    rw [equivFun_mul, equivFun_basis]
    exact (product_one _).2
  · exact ⟨2 * x 0, -(x 0 ^ 2 + 6 * x 1 ^ 2 + 2 * x 2 ^ 2), by
      rw [mul_self_eq, neg_smul, sub_eq_add_neg]⟩

/-- The vector form of commutativity when `2 = 0`. -/
private theorem product_comm (h2 : (2 : R) = 0) (p q : Fin 3 → R) :
    product R p q = product R q p := by
  funext k
  fin_cases k <;> simp [product]
  · ring
  · linear_combination (2 * (p 2 * q 1 - p 1 * q 2)) * h2
  · ring

/-- The trionions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero (h2 : (2 : R) = 0) :
    Properties.IsCommutative (Trionions R) := by
  rw [isCommutative_iff]
  intro x y
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_mul]
  exact product_comm h2 _ _

/-- The vector form of associativity when `6 = 0`. -/
private theorem product_assoc (h6 : (6 : R) = 0) (p q r : Fin 3 → R) :
    product R (product R p q) r = product R p (product R q r) := by
  funext k
  fin_cases k <;> simp [product]
  · linear_combination (-2 * p 1 * q 1 * r 2 + 4 * p 1 * q 2 * r 1 - 2 * p 2 * q 1 * r 1) * h6
  · linear_combination (p 1 * q 2 * r 2 - p 2 * q 2 * r 1) * h6
  · linear_combination (-p 1 * q 1 * r 2 + p 2 * q 1 * r 1) * h6

/-- The trionions are associative over a commutative ring in which `6 = 0`. -/
theorem isAssociative_of_six_eq_zero (h6 : (6 : R) = 0) :
    Properties.IsAssociative (Trionions R) := by
  rw [isAssociative_iff]
  intro x y z
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_mul, equivFun_mul, equivFun_mul]
  exact product_assoc h6 _ _ _

/-- The trionions are associative over a commutative ring in which `2 = 0`. -/
theorem isAssociative_of_two_eq_zero (h2 : (2 : R) = 0) :
    Properties.IsAssociative (Trionions R) :=
  isAssociative_of_six_eq_zero (by linear_combination 3 * h2)

/-- The trionions are associative over a commutative ring in which `3 = 0`. -/
theorem isAssociative_of_three_eq_zero (h3 : (3 : R) = 0) :
    Properties.IsAssociative (Trionions R) :=
  isAssociative_of_six_eq_zero (by linear_combination 2 * h3)

/-- In the trionions over a commutative ring, the commutator `UV - VU` is `-4U`. -/
theorem commutator_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 2 - basis R 2 * basis R 1 = (-4 : R) • basis R 1 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- In the trionions over a commutative ring, the left associator `(UU)V - U(UV)` is `-12 - 6V`. -/
theorem alternative_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 1 * basis R 2 - basis R 1 * (basis R 1 * basis R 2) =
      (-12 : R) • basis R 0 + (-6 : R) • basis R 2 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_add, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- In the trionions over a commutative ring, the difference `(UV)U - U(VU)` is `24`, that is,
`24` times the identity `1`. -/
theorem flexible_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 2 * basis R 1 - basis R 1 * (basis R 2 * basis R 1) =
      (24 : R) • basis R 0 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- In the trionions over a commutative ring, `(V - 2)U = 0`. -/
theorem zero_divisors (R : Type*) [CommRing R] :
    (basis R 2 - (2 : R) • basis R 0) * basis R 1 = 0 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_smul, map_zero, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- The coordinate `k` of a basis element is `1` at `k` and `0` elsewhere. -/
private theorem basis_apply (i k : Fin 3) : basis R i k = if i = k then 1 else 0 :=
  StructAlg.basis_apply i k

/-- The trionions are not commutative over a commutative ring in which `4 ≠ 0`, such as a field
whose characteristic is not `2`. -/
theorem not_isCommutative (h4 : (4 : R) ≠ 0) : ¬Properties.IsCommutative (Trionions R) := by
  intro h
  have hw := commutator_witness R
  rw [isCommutative_iff.1 h, sub_self] at hw
  have h1 := congrArg (fun v : Trionions R => v 1) hw
  simp [basis_apply] at h1
  exact h4 h1

/-- The trionions are not alternative over a commutative ring in which `6 ≠ 0`, such as a field
whose characteristic is neither `2` nor `3`. -/
theorem not_isAlternative (h6 : (6 : R) ≠ 0) : ¬Properties.IsAlternative (Trionions R) := by
  intro h
  have hw := alternative_witness R
  rw [(h _ _).1, sub_self] at hw
  have h2 := congrArg (fun v : Trionions R => v 2) hw
  simp [basis_apply] at h2
  exact h6 h2

/-- The trionions are not flexible over a commutative ring in which `24 ≠ 0`, such as a field
whose characteristic is neither `2` nor `3`. -/
theorem not_isFlexible (h24 : (24 : R) ≠ 0) : ¬Properties.IsFlexible (Trionions R) := by
  intro h
  have hw := flexible_witness R
  rw [h, sub_self] at hw
  have h0 := congrArg (fun v : Trionions R => v 0) hw
  simp [basis_apply] at h0
  exact h24 h0.symm

/-- The trionions are not a division algebra over any commutative ring, in particular over the
real numbers. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (Trionions R) := by
  intro h
  have : Nontrivial (Trionions R) := h.1
  have : Nontrivial R := Module.nontrivial R (Trionions R)
  refine not_isDivisionAlgebra_of_mul_eq_zero (fun h0 => ?_) ((basis R).ne_zero 1)
    (zero_divisors R) h
  have := congrArg (fun v : Trionions R => v 2) h0
  simp [basis_apply] at this

end Trionions

end Catalogue
