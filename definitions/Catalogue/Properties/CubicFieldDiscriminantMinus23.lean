import Catalogue.CubicFieldDiscriminantMinus23
import Catalogue.Properties.Support.Rings
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The properties of the cubic field `K := ℚ[x]/(x^3 - x^2 + 1)` of discriminant `-23` that the
record O000963 asserts.

* The polynomial `f := x^3 - x^2 + 1` is irreducible over `ℚ`, since its reduction
  `x^3 + x^2 + 1` modulo `2` has no root in `𝔽_2` (`irreducible`), so `K` is a field (`isField`).
* `K` is unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`), and
  as a field of characteristic `0` it is separable over `ℚ` and perfect (`isSeparableExtension`,
  `perfectField`).
* `K` is not Galois over `ℚ` (`not_isGaloisExtension`): if it were, `f` would split in `K` as
  `(x - a)(x - b)(x - c)`, and Vieta's relations would give
  `((a - b)(a - c)(b - c))^2 = -23`, so that `x^2 + 23` would split in `K`, while its degree `2`
  does not divide `[K : ℚ] = 3`. -/

namespace Catalogue.CubicFieldDiscriminantMinus23

open Polynomial Properties

/-- The polynomial `x^3 - x^2 + 1` is irreducible over `ℚ`, since its reduction `x^3 + x^2 + 1`
modulo `2` has no root in `𝔽_2`. -/
theorem irreducible : Irreducible (X ^ 3 - X ^ 2 + 1 : ℚ[X]) := by
  have h := irreducible_map_rat_of_mod_two (f := (X ^ 3 - X ^ 2 + 1 : ℤ[X])) (by monicity!)
    (by
      rw [Finset.mem_Icc]
      have : ((X ^ 3 - X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
          Polynomial.map_one]
        compute_degree!
      omega)
    (by
      intro x
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_one, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_one]
      revert x
      decide)
  simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one] using h

instance : Fact (Irreducible (X ^ 3 - X ^ 2 + 1 : ℚ[X])) :=
  ⟨irreducible⟩

/-- The cubic field `ℚ[x]/(x^3 - x^2 + 1)` is a field. -/
theorem isField : Properties.IsField CubicFieldDiscriminantMinus23 :=
  isField_adjoinRoot irreducible

/-- The cubic field `ℚ[x]/(x^3 - x^2 + 1)` is unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital CubicFieldDiscriminantMinus23 :=
  isUnital_of_mulOneClass

/-- The cubic field `ℚ[x]/(x^3 - x^2 + 1)` is associative. -/
theorem isAssociative : IsAssociative CubicFieldDiscriminantMinus23 :=
  isAssociative_of_semigroup

/-- The cubic field `ℚ[x]/(x^3 - x^2 + 1)` is commutative. -/
theorem isCommutative : IsCommutative CubicFieldDiscriminantMinus23 :=
  isCommutative_of_commMagma

/-- The cubic field `ℚ[x]/(x^3 - x^2 + 1)` is a separable extension of `ℚ`. -/
theorem isSeparableExtension : IsSeparableExtension ℚ CubicFieldDiscriminantMinus23 :=
  have := (AdjoinRoot.powerBasis irreducible.ne_zero).finite
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- The cubic field `ℚ[x]/(x^3 - x^2 + 1)` is perfect, being of characteristic `0`. -/
theorem perfectField : PerfectField CubicFieldDiscriminantMinus23 :=
  have : CharZero CubicFieldDiscriminantMinus23 :=
    charZero_of_injective_algebraMap (algebraMap ℚ CubicFieldDiscriminantMinus23).injective
  PerfectField.ofCharZero

/-- The polynomial `x^2 + 23` is irreducible over `ℚ`, having no rational root. -/
private theorem irreducible_sq_add : Irreducible (X ^ 2 + 23 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 2 + 23 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [this]
    decide
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_ofNat] at hx
    nlinarith [sq_nonneg x]

/-- The cubic field `ℚ[x]/(x^3 - x^2 + 1)` is not a Galois extension of `ℚ`. -/
theorem not_isGaloisExtension : ¬IsGaloisExtension ℚ CubicFieldDiscriminantMinus23 := by
  intro h
  have hm : (X ^ 3 - X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 3 - X ^ 2 + 1 : ℚ[X]).natDegree = 3 := by compute_degree!
  have hn : Normal ℚ CubicFieldDiscriminantMinus23 := h.to_normal
  have hs := hn.splits (AdjoinRoot.root (X ^ 3 - X ^ 2 + 1 : ℚ[X]))
  have hmin : minpoly ℚ (AdjoinRoot.root (X ^ 3 - X ^ 2 + 1 : ℚ[X])) = X ^ 3 - X ^ 2 + 1 :=
    (AdjoinRoot.minpoly_root irreducible.ne_zero).trans
      (by rw [hm.leadingCoeff, inv_one, C_1, mul_one])
  rw [hmin] at hs
  obtain ⟨a, b, c, habc⟩ := exists_eq_prod_of_splits_cubic hs (hm.map _)
    (by rw [natDegree_map, hdeg])
  rw [prod_X_sub_C_three] at habc
  have hmap : (X ^ 3 - X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ CubicFieldDiscriminantMinus23) =
      X ^ 3 - X ^ 2 + 1 := by
    simp
  rw [hmap] at habc
  obtain ⟨c2, c1, c0⟩ := coeff_cubic (a + b + c) (a * b + b * c + c * a) (a * b * c)
  have e2 : (X ^ 3 - X ^ 2 + 1 : CubicFieldDiscriminantMinus23[X]).coeff 2 = -1 := by
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_one]; norm_num
  have e1 : (X ^ 3 - X ^ 2 + 1 : CubicFieldDiscriminantMinus23[X]).coeff 1 = 0 := by
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_one]; norm_num
  have e0 : (X ^ 3 - X ^ 2 + 1 : CubicFieldDiscriminantMinus23[X]).coeff 0 = 1 := by
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_one]; norm_num
  have h2 : a + b + c = 1 := by
    have := e2.symm.trans ((congrArg (coeff · 2) habc).trans c2); linear_combination this
  have h1 : a * b + b * c + c * a = 0 := by
    have := e1.symm.trans ((congrArg (coeff · 1) habc).trans c1); linear_combination -this
  have h0 : a * b * c = -1 := by
    have := e0.symm.trans ((congrArg (coeff · 0) habc).trans c0); linear_combination this
  have hδ : ((a - b) * (a - c) * (b - c)) ^ 2 = -23 := by
    linear_combination (4 * ((a + b + c) ^ 2 + (a + b + c) + 1)) * h2 +
      ((a + b + c) ^ 2 * (a * b + b * c + c * a) - 4 * (a * b + b * c + c * a) ^ 2 +
        18 * (a + b + c) * (a * b * c)) * h1 +
      (-4 * (a + b + c) ^ 3 - 27 * (a * b * c - 1)) * h0
  have hsplit : ((X ^ 2 + 23 : ℚ[X]).map (algebraMap ℚ CubicFieldDiscriminantMinus23)).Splits := by
    have hfac : (X ^ 2 + 23 : ℚ[X]).map (algebraMap ℚ CubicFieldDiscriminantMinus23) =
        (X - C ((a - b) * (a - c) * (b - c))) * (X - C (-((a - b) * (a - c) * (b - c)))) := by
      have h23 : (X ^ 2 + 23 : ℚ[X]).map (algebraMap ℚ CubicFieldDiscriminantMinus23) =
          X ^ 2 - C (-23) := by
        simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_ofNat, map_neg,
          sub_neg_eq_add]
        rw [map_ofNat]
      rw [h23, ← hδ, map_neg, map_pow]
      ring
    rw [hfac]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have hdvd := Polynomial.Irreducible.natDegree_dvd_finrank irreducible_sq_add hsplit
  have hfin : Module.finrank ℚ CubicFieldDiscriminantMinus23 = 3 := by
    rw [(AdjoinRoot.powerBasis irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have h2deg : (X ^ 2 + 23 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hfin, h2deg] at hdvd
  norm_num at hdvd

end Catalogue.CubicFieldDiscriminantMinus23
