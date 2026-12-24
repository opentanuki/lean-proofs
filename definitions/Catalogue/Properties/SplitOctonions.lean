import Catalogue.SplitOctonions
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the split octonions that the record O000303 asserts, and the property
`division-algebra`, which the record does not yet state. Elements are written in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, numbered `0, …, 7`, and the product is Zorn's product of
vector matrices.

* The split octonions are unital, with identity `e_1 + e_2`, and alternative over every
  commutative ring (`isUnital`, `isAlternative`); the alternative laws are polynomial identities
  with integer coefficients in the coordinates.
* `e_1 u_1 = u_1` and `u_1 e_1 = 0`, `(e_1 u_1) u_2 = v_3` and `e_1 (u_1 u_2) = 0`, and
  `e_1 e_2 = 0` (`witnesses`), so over a nonzero ring the split octonions are neither commutative
  nor associative (`not_isCommutative`, `not_isAssociative`), and over every commutative ring they
  are not a division algebra (`not_isDivisionAlgebra`). -/

namespace Catalogue

open OpenTanuki Properties Matrix

namespace SplitOctonions

/-- The split octonions are unital, with identity `e_1 + e_2`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (SplitOctonions R) :=
  ⟨⟨identity R, fun x => ⟨identity_mul x, mul_identity x⟩⟩⟩

/-- The alternative laws for Zorn's product, as identities of coordinate vectors. -/
private theorem zornProduct_alternative {R : Type*} [CommRing R] (p q : Fin 8 → R) :
    zornProduct R p (zornProduct R p q) = zornProduct R (zornProduct R p p) q ∧
      zornProduct R (zornProduct R q p) p = zornProduct R q (zornProduct R p p) := by
  constructor <;> funext k <;> fin_cases k <;>
    simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The split octonions are alternative over every commutative ring. -/
theorem isAlternative (R : Type*) [CommRing R] : Properties.IsAlternative (SplitOctonions R) := by
  intro x y
  constructor
  · rw [mul_eq_zornProduct x (x * y), mul_eq_zornProduct x y, mul_eq_zornProduct (x * x) y,
      mul_eq_zornProduct x x]
    exact (zornProduct_alternative x y).1
  · rw [mul_eq_zornProduct (y * x) x, mul_eq_zornProduct y x, mul_eq_zornProduct y (x * x),
      mul_eq_zornProduct x x]
    exact (zornProduct_alternative x y).2

/-- The basis element `i` has coordinate `1` at `i` and `0` elsewhere. -/
private theorem basis_eq_single {R : Type*} [CommRing R] (i : Fin 8) :
    (basis R i : Fin 8 → R) = Pi.single i 1 := by
  funext k
  rw [basis, StructAlg.basis_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The product of two basis elements is Zorn's product of the corresponding unit vectors. -/
private theorem basis_mul_basis {R : Type*} [CommRing R] (i j : Fin 8) :
    basis R i * basis R j = (zornProduct R (Pi.single i 1) (Pi.single j 1) : Fin 8 → R) := by
  rw [mul_eq_zornProduct, basis_eq_single, basis_eq_single]

/-- In the split octonions over a commutative ring, `e_1 u_1 = u_1`, `u_1 e_1 = 0`,
`(e_1 u_1) u_2 = v_3`, `e_1 (u_1 u_2) = 0`, and `e_1 e_2 = 0`, where `e_1, u_1, u_2, v_3, e_2` are
the basis elements with indices `0, 1, 2, 6, 7`. -/
theorem witnesses (R : Type*) [CommRing R] :
    basis R 0 * basis R 1 = basis R 1 ∧ basis R 1 * basis R 0 = 0 ∧
      basis R 0 * basis R 1 * basis R 2 = basis R 6 ∧ basis R 0 * (basis R 1 * basis R 2) = 0 ∧
      basis R 0 * basis R 7 = 0 := by
  have h01 : basis R 0 * basis R 1 = basis R 1 := by
    rw [basis_mul_basis, basis_eq_single]
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]
  have h10 : basis R 1 * basis R 0 = 0 := by
    rw [basis_mul_basis]
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]
  have h12 : basis R 1 * basis R 2 = basis R 6 := by
    rw [basis_mul_basis, basis_eq_single]
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]
  have h06 : basis R 0 * basis R 6 = 0 := by
    rw [basis_mul_basis]
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]
  have h07 : basis R 0 * basis R 7 = 0 := by
    rw [basis_mul_basis]
    refine StructAlg.ext fun k => ?_
    fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]
  exact ⟨h01, h10, by rw [h01, h12], by rw [h12, h06], h07⟩

/-- A basis element of the split octonions over a nonzero ring is not zero. -/
private theorem basis_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (i : Fin 8) :
    basis R i ≠ 0 :=
  (basis R).ne_zero i

/-- The split octonions are not commutative over a nonzero commutative ring. -/
theorem not_isCommutative (R : Type*) [CommRing R] [Nontrivial R] :
    ¬Properties.IsCommutative (SplitOctonions R) := by
  intro h
  obtain ⟨h1, h2, -⟩ := witnesses R
  exact basis_ne_zero 1 (h1.symm.trans ((isCommutative_iff.1 h _ _).trans h2))

/-- The split octonions are not associative over a nonzero commutative ring. -/
theorem not_isAssociative (R : Type*) [CommRing R] [Nontrivial R] :
    ¬Properties.IsAssociative (SplitOctonions R) := by
  intro h
  obtain ⟨-, -, h3, h4, -⟩ := witnesses R
  exact basis_ne_zero 6 (h3.symm.trans ((isAssociative_iff.1 h _ _ _).trans h4))

/-- The split octonions are not a division algebra over any commutative ring. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (SplitOctonions R) := by
  intro h
  have : Nontrivial (SplitOctonions R) := h.1
  have : Nontrivial R := Module.nontrivial R (SplitOctonions R)
  exact not_isDivisionAlgebra_of_mul_eq_zero (basis_ne_zero 0) (basis_ne_zero 7)
    (witnesses R).2.2.2.2 h

end SplitOctonions

end Catalogue
