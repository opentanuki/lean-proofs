import Catalogue.Pentarnions
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the pentarnions that the record O000013 asserts. Elements are written in the
basis `1, I, J, K, L`, numbered `0, …, 4`, and identities between products are checked on
coordinates, where the product is the record's `(a, u)(b, v) := (ab - 2 u ⬝ v, av + bu + u × v)`.

* The pentarnions are unital, with identity `1` (`isUnital`), and every element satisfies
  `x x = 2a x - N(x) 1` for `x = (a, u)` and `N(x) := a^2 + 2 u ⬝ u` (`mul_self_eq`), so they are
  power-associative (`isPowerAssociative`).
* The commutator `xy - yx = (0, 2 u × v)` vanishes when `2 = 0` (`isCommutative_of_two_eq_zero`),
  and every coordinate of `(xy)x - x(yx)` is a multiple of `8` (`isFlexible_of_two_eq_zero`).
* `IJ - JI = 2K + 2L`, `(IJ)K - I(JK) = I + 2J + K`, `(II)J - I(IJ) = K + L`,
  `((I + K)L)(I + K) - (I + K)(L(I + K)) = 8`, and `(I - 1)(K - L) = 0` (`commutator_witness`,
  `associator_witness`, `alternative_witness`, `flexible_witness`, `zero_divisors`). So the
  pentarnions are not commutative when `2 ≠ 0` (`not_isCommutative`), not associative and not
  alternative over every nonzero ring (`not_isAssociative`, `not_isAlternative`), not flexible when
  `8 ≠ 0` (`not_isFlexible`), and not a division algebra over any commutative ring
  (`not_isDivisionAlgebra`); the record proves the last claim over the real numbers by Hopf's
  theorem, while the zero divisors `I - 1` and `K - L` give it over every ring. -/

namespace Catalogue

open OpenTanuki Properties

namespace Pentarnions

variable {R : Type*} [CommRing R]

/-- The coordinates of a product are the record's product of the coordinates. -/
theorem equivFun_mul (x y : Pentarnions R) :
    StructAlg.equivFun (x * y) = product R (StructAlg.equivFun x) (StructAlg.equivFun y) :=
  mul_eq_product x y

/-- The basis element `i` has coordinate `1` at `i` and `0` elsewhere. -/
theorem equivFun_basis (i : Fin 5) :
    StructAlg.equivFun (basis R i) = fun k => if i = k then 1 else 0 := by
  funext k
  rw [StructAlg.equivFun_apply, basis, StructAlg.basis_apply]

/-- The vector `(1, 0, 0, 0, 0)` of the identity is a two-sided identity for the product. -/
private theorem product_one (p : Fin 5 → R) :
    product R (fun k => if (0 : Fin 5) = k then 1 else 0) p = p ∧
      product R p (fun k => if (0 : Fin 5) = k then 1 else 0) = p := by
  constructor <;> funext k <;> fin_cases k <;> simp [product]

/-- The vector form of `x x = 2a x - N(x) 1`. -/
private theorem product_self (p : Fin 5 → R) :
    product R p p = (2 * p 0) • p -
      (p 0 ^ 2 + 2 * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2)) •
        fun k => if (0 : Fin 5) = k then 1 else 0 := by
  funext k
  fin_cases k <;> simp [product] <;> ring

/-- The pentarnions are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (Pentarnions R) := by
  refine ⟨⟨basis R 0, fun x => ⟨StructAlg.equivFun.injective ?_, StructAlg.equivFun.injective ?_⟩⟩⟩
  · rw [equivFun_mul, equivFun_basis]
    exact (product_one _).1
  · rw [equivFun_mul, equivFun_basis]
    exact (product_one _).2

/-- Every pentarnion `x = (a, u)` satisfies `x x = 2a x - N(x) 1` with
`N(x) := a^2 + 2 (u₁^2 + u₂^2 + u₃^2 + u₄^2)`. -/
theorem mul_self_eq (x : Pentarnions R) :
    x * x = (2 * x 0) • x -
      (x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)) • basis R 0 := by
  apply StructAlg.equivFun.injective
  rw [map_sub, map_smul, map_smul, equivFun_mul, equivFun_basis]
  exact product_self _

/-- The pentarnions are power-associative over every commutative ring. -/
theorem isPowerAssociative (R : Type*) [CommRing R] :
    Properties.IsPowerAssociative (Pentarnions R) := by
  refine isPowerAssociative_of_mul_self_eq (R := R) (basis R 0) (fun x => ⟨?_, ?_⟩) (fun x => ?_)
  · apply StructAlg.equivFun.injective
    rw [equivFun_mul, equivFun_basis]
    exact (product_one _).1
  · apply StructAlg.equivFun.injective
    rw [equivFun_mul, equivFun_basis]
    exact (product_one _).2
  · exact ⟨2 * x 0, -(x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)), by
      rw [mul_self_eq, neg_smul, sub_eq_add_neg]⟩

/-- The vector form of commutativity when `2 = 0`. -/
private theorem product_comm (h2 : (2 : R) = 0) (p q : Fin 5 → R) :
    product R p q = product R q p := by
  funext k
  fin_cases k <;> simp [product]
  · ring
  · linear_combination (p 2 * q 3 - p 2 * q 4 - p 3 * q 2 - p 3 * q 4 + p 4 * q 2 + p 4 * q 3) * h2
  · linear_combination (-p 1 * q 3 - p 1 * q 4 + p 3 * q 1 - p 3 * q 4 + p 4 * q 1 + p 4 * q 3) * h2
  · linear_combination (p 1 * q 2 - p 1 * q 4 - p 2 * q 1 - p 2 * q 4 + p 4 * q 1 + p 4 * q 2) * h2
  · linear_combination (p 1 * q 2 - p 1 * q 3 - p 2 * q 1 + p 2 * q 3 + p 3 * q 1 - p 3 * q 2) * h2

/-- The pentarnions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero (h2 : (2 : R) = 0) :
    Properties.IsCommutative (Pentarnions R) := by
  rw [isCommutative_iff]
  intro x y
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_mul]
  exact product_comm h2 _ _

/-- The vector form of flexibility when `2 = 0`. -/
private theorem product_flexible (h2 : (2 : R) = 0) (p q : Fin 5 → R) :
    product R (product R p q) p = product R p (product R q p) := by
  funext k
  fin_cases k <;> simp [product]
  · linear_combination (4 * (p 1 * p 2 * q 4 + p 1 * p 3 * q 4 - p 1 * p 4 * q 2 + p 2 * p 3 * q 4 -
      p 2 * p 4 * q 3 - p 3 * p 4 * q 1)) * h2
  all_goals ring

/-- The pentarnions are flexible over a commutative ring in which `2 = 0`. -/
theorem isFlexible_of_two_eq_zero (h2 : (2 : R) = 0) : Properties.IsFlexible (Pentarnions R) := by
  intro x y
  apply StructAlg.equivFun.injective
  rw [equivFun_mul, equivFun_mul, equivFun_mul, equivFun_mul]
  exact product_flexible h2 _ _

/-- In the pentarnions over a commutative ring, with `I, J, K, L` the basis elements other than
`1`, the commutator `IJ - JI` is `2K + 2L`. -/
theorem commutator_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 2 - basis R 2 * basis R 1 = (2 : R) • (basis R 3 + basis R 4) := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_add, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- In the pentarnions over a commutative ring, the associator `(IJ)K - I(JK)` is `I + 2J + K`. -/
theorem associator_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 2 * basis R 3 - basis R 1 * (basis R 2 * basis R 3) =
      basis R 1 + (2 : R) • basis R 2 + basis R 3 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_add, map_smul, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- In the pentarnions over a commutative ring, the left associator `(II)J - I(IJ)` is `K + L`. -/
theorem alternative_witness (R : Type*) [CommRing R] :
    basis R 1 * basis R 1 * basis R 2 - basis R 1 * (basis R 1 * basis R 2) =
      basis R 3 + basis R 4 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_add, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- The coordinates of `I + K` and `L`. -/
private theorem equivFun_flexible_pair :
    StructAlg.equivFun (basis R 1 + basis R 3) = ![0, 1, 0, 1, 0] ∧
      StructAlg.equivFun (basis R 4) = ![0, 0, 0, 0, 1] := by
  rw [map_add, equivFun_basis, equivFun_basis, equivFun_basis]
  constructor <;> funext k <;> fin_cases k <;> simp

/-- In the pentarnions over a commutative ring, for `x := I + K` and `y := L`, the difference
`(xy)x - x(yx)` is `8`, that is, `8` times the identity `1`. -/
theorem flexible_witness (R : Type*) [CommRing R] :
    (basis R 1 + basis R 3) * basis R 4 * (basis R 1 + basis R 3) -
        (basis R 1 + basis R 3) * (basis R 4 * (basis R 1 + basis R 3)) = (8 : R) • basis R 0 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_smul, equivFun_mul]
  rw [equivFun_flexible_pair.1, equivFun_flexible_pair.2, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- In the pentarnions over a commutative ring, `(I - 1)(K - L) = 0`. -/
theorem zero_divisors (R : Type*) [CommRing R] :
    (basis R 1 - basis R 0) * (basis R 3 - basis R 4) = 0 := by
  apply StructAlg.equivFun.injective
  simp only [map_sub, map_zero, equivFun_mul, equivFun_basis]
  funext k
  fin_cases k <;> norm_num [product]

/-- The coordinate `k` of a basis element is `1` at `k` and `0` elsewhere. -/
private theorem basis_apply (i k : Fin 5) : basis R i k = if i = k then 1 else 0 :=
  StructAlg.basis_apply i k

/-- The pentarnions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative (h2 : (2 : R) ≠ 0) : ¬Properties.IsCommutative (Pentarnions R) := by
  intro h
  have hw := commutator_witness R
  rw [isCommutative_iff.1 h, sub_self] at hw
  have h3 := congrArg (fun v : Pentarnions R => v 3) hw
  simp [basis_apply] at h3
  exact h2 h3.symm

/-- The pentarnions are not associative over a nonzero commutative ring. -/
theorem not_isAssociative [Nontrivial R] : ¬Properties.IsAssociative (Pentarnions R) := by
  intro h
  have hw := associator_witness R
  rw [isAssociative_iff.1 h, sub_self] at hw
  have h1 := congrArg (fun v : Pentarnions R => v 1) hw
  simp [basis_apply] at h1

/-- The pentarnions are not alternative over a nonzero commutative ring. -/
theorem not_isAlternative [Nontrivial R] : ¬Properties.IsAlternative (Pentarnions R) := by
  intro h
  have hw := alternative_witness R
  rw [(h _ _).1, sub_self] at hw
  have h3 := congrArg (fun v : Pentarnions R => v 3) hw
  simp [basis_apply] at h3

/-- The pentarnions are not flexible over a commutative ring in which `8 ≠ 0`, such as a field
whose characteristic is not `2`. -/
theorem not_isFlexible (h8 : (8 : R) ≠ 0) : ¬Properties.IsFlexible (Pentarnions R) := by
  intro h
  have hw := flexible_witness R
  rw [h, sub_self] at hw
  have h0 := congrArg (fun v : Pentarnions R => v 0) hw
  simp [basis_apply] at h0
  exact h8 h0.symm

/-- The pentarnions are not a division algebra over any commutative ring, in particular over the
real numbers. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (Pentarnions R) := by
  intro h
  have : Nontrivial (Pentarnions R) := h.1
  have : Nontrivial R := Module.nontrivial R (Pentarnions R)
  refine not_isDivisionAlgebra_of_mul_eq_zero (fun h0 => ?_) (fun h0 => ?_)
    (zero_divisors R) h
  · have := congrArg (fun v : Pentarnions R => v 1) h0
    simp [basis_apply] at this
  · have := congrArg (fun v : Pentarnions R => v 3) h0
    simp [basis_apply] at this

end Pentarnions

end Catalogue
