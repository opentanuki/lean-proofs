import Catalogue.CayleyIntegralOctonions
import Catalogue.Properties.Support.Rings

/-! The properties of the Cayley integral octonions, the octavians, that the record O000968
asserts. The ring is `StructAlg ℤ CayleyIntegralOctonions.tensor` on the coordinates in the
integral basis `b_0, …, b_7` of the record, and each identity is checked on its structure
constants.

* The octavians are unital, with identity `b_0` (`isUnital`), and alternative, as their structure
  constants satisfy the alternative laws and their linearizations (`isAlternative`), hence
  flexible (`isFlexible`).
* They are power-associative (`isPowerAssociative`), since every octavian `x` satisfies
  `x^2 = Tr(x) x - N(x) b_0` with the trace `Tr(x) = 2x_0 + x_3 + x_5 + x_7` and the norm `N(x)`
  of the record.
* They are neither associative nor commutative (`not_isAssociative`, `not_isCommutative`), not a
  division algebra, since `2x = b_0` has no solution (`not_isDivisionAlgebra`), and infinite
  (`not_finite`). -/

namespace Catalogue.CayleyIntegralOctonions

open OpenTanuki Properties

/-- The basis element `b_0` is a left identity in the structure constants, `T 0 j k = δ_jk`. -/
theorem tensor_one_left : ∀ j k : Fin 8, tensor 0 j k = if j = k then 1 else 0 := by
  decide +kernel

/-- The basis element `b_0` is a right identity in the structure constants, `T i 0 k = δ_ik`. -/
theorem tensor_one_right : ∀ i k : Fin 8, tensor i 0 k = if i = k then 1 else 0 := by
  decide +kernel

/-- The octavians are unital, with identity `b_0`. -/
theorem isUnital : Properties.IsUnital CayleyIntegralOctonions :=
  StructAlg.isUnital_of_tensor 0 tensor_one_left tensor_one_right

/-- The octavians are not associative: the structure constants violate the associativity
equations, for instance for `(b_1 b_2) b_4` and `b_1 (b_2 b_4)`. -/
theorem not_isAssociative : ¬IsAssociative CayleyIntegralOctonions := by
  rw [StructAlg.isAssociative_iff_tensor]
  decide +kernel

/-- The octavians are not commutative: the structure constants of `b_1 b_2` and `b_2 b_1`
differ. -/
theorem not_isCommutative : ¬IsCommutative CayleyIntegralOctonions := by
  rw [StructAlg.isCommutative_iff_tensor]
  decide +kernel

/-- The octavians are alternative: their structure constants satisfy the left and right
alternative laws and their linearizations on basis elements, checked by evaluation. -/
theorem isAlternative : IsAlternative CayleyIntegralOctonions :=
  StructAlg.isAlternative_of_tensor (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The octavians are flexible, being alternative. -/
theorem isFlexible : IsFlexible CayleyIntegralOctonions :=
  isAlternative.isFlexible

/-- The octavians are power-associative: every octavian `x` satisfies
`x^2 = Tr(x) x - N(x) b_0`, with `Tr(x) := 2x_0 + x_3 + x_5 + x_7` and the norm
`N(x) := ∑ i, x_i^2 + ∑ x_i x_j` over the eighteen pairs of the record, so that `b_0` and `x` span
an associative subalgebra. -/
theorem isPowerAssociative : IsPowerAssociative CayleyIntegralOctonions := by
  refine isPowerAssociative_of_mul_self_eq (R := ℤ) (StructAlg.basis 0)
    (fun x => ⟨StructAlg.basis_mul_of_tensor tensor_one_left x,
      StructAlg.mul_basis_of_tensor tensor_one_right x⟩) fun x =>
    ⟨2 * x 0 + x 3 + x 5 + x 7, -((∑ i, x i ^ 2) +
      x 0 * x 3 + x 0 * x 5 + x 0 * x 7 + x 1 * x 3 + x 1 * x 5 + x 1 * x 6 +
      x 2 * x 3 + x 2 * x 6 + x 2 * x 7 + x 3 * x 5 + x 3 * x 6 + x 3 * x 7 +
      x 4 * x 5 + x 4 * x 6 + x 4 * x 7 + x 5 * x 6 + x 5 * x 7 + x 6 * x 7), ?_⟩
  refine StructAlg.ext fun k => ?_
  show (x * x) k = (2 * x 0 + x 3 + x 5 + x 7) * x k + -((∑ i, x i ^ 2) +
      x 0 * x 3 + x 0 * x 5 + x 0 * x 7 + x 1 * x 3 + x 1 * x 5 + x 1 * x 6 +
      x 2 * x 3 + x 2 * x 6 + x 2 * x 7 + x 3 * x 5 + x 3 * x 6 + x 3 * x 7 +
      x 4 * x 5 + x 4 * x 6 + x 4 * x 7 + x 5 * x 6 + x 5 * x 7 + x 6 * x 7) *
      (StructAlg.basis 0 : CayleyIntegralOctonions) k
  rw [StructAlg.mul_apply, StructAlg.basis_apply]
  fin_cases k <;>
  simp [Fin.sum_univ_eight, CayleyIntegralOctonions.tensor] <;> ring

/-- The octavians are not a division algebra: multiplication by `2 = b_0 + b_0` is not surjective,
since the coordinate of `b_0` in `2x` is even and in `b_0` it is `1`. -/
theorem not_isDivisionAlgebra : ¬IsDivisionAlgebra CayleyIntegralOctonions := by
  rintro ⟨-, h⟩
  have he : ∀ x : CayleyIntegralOctonions, StructAlg.basis 0 * x = x :=
    StructAlg.basis_mul_of_tensor tensor_one_left
  have h2 : (StructAlg.basis 0 + StructAlg.basis 0 : CayleyIntegralOctonions) ≠ 0 := fun h0 => by
    have := congrArg (fun y : CayleyIntegralOctonions => y 0) h0
    simp [StructAlg.basis_apply] at this
  obtain ⟨x, hx⟩ := (h _ h2).1.2 (StructAlg.basis 0)
  simp only [add_mul, he] at hx
  have := congrArg (fun y : CayleyIntegralOctonions => y 0) hx
  simp [StructAlg.basis_apply] at this
  omega

/-- The octavians are infinite. -/
theorem not_finite : ¬Finite CayleyIntegralOctonions :=
  not_finite_of_basis_int CayleyIntegralOctonions.basis

end Catalogue.CayleyIntegralOctonions
