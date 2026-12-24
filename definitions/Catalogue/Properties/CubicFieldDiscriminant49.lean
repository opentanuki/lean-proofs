import Catalogue.CubicFieldDiscriminant49
import Catalogue.Properties.Support.Rings
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect

/-! The properties of the cubic field `K := ℚ[x]/(x^3 - x^2 - 2x + 1)` of discriminant `49` that the
record O000964 asserts.

* The polynomial `f := x^3 - x^2 - 2x + 1` is irreducible over `ℚ`, since its reduction
  `x^3 + x^2 + 1` modulo `2` has no root in `𝔽_2` (`irreducible`), so `K` is a field (`isField`).
* `K` is unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`), and
  as a field of characteristic `0` it is separable over `ℚ` and perfect (`isSeparableExtension`,
  `perfectField`).
* `K` is Galois over `ℚ` (`isGaloisExtension`): with `θ` the class of `x`, the roots of `f` are
  `θ`, `2 - θ^2`, and `θ^2 - θ - 1`, so `K` is a splitting field of the separable polynomial
  `f`. -/

namespace Catalogue.CubicFieldDiscriminant49

open Polynomial Properties

/-- The polynomial `x^3 - x^2 - 2x + 1` is irreducible over `ℚ`, since its reduction
`x^3 + x^2 + 1` modulo `2` has no root in `𝔽_2`. -/
theorem irreducible : Irreducible (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]) := by
  have h := irreducible_map_rat_of_mod_two (f := (X ^ 3 - X ^ 2 - 2 * X + 1 : ℤ[X]))
    (by monicity!)
    (by
      rw [Finset.mem_Icc]
      have : ((X ^ 3 - X ^ 2 - 2 * X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
          map_X, Polynomial.map_one, Polynomial.map_ofNat]
        compute_degree!
      omega)
    (by
      intro x
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        map_X, Polynomial.map_one, Polynomial.map_ofNat, IsRoot, eval_add, eval_sub, eval_pow,
        eval_mul, eval_X, eval_one, eval_ofNat]
      revert x
      decide)
  simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    map_X, Polynomial.map_one, Polynomial.map_ofNat] using h

instance : Fact (Irreducible (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X])) :=
  ⟨irreducible⟩

/-- The cubic field `ℚ[x]/(x^3 - x^2 - 2x + 1)` is a field. -/
theorem isField : Properties.IsField CubicFieldDiscriminant49 :=
  isField_adjoinRoot irreducible

/-- The cubic field `ℚ[x]/(x^3 - x^2 - 2x + 1)` is unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital CubicFieldDiscriminant49 :=
  isUnital_of_mulOneClass

/-- The cubic field `ℚ[x]/(x^3 - x^2 - 2x + 1)` is associative. -/
theorem isAssociative : IsAssociative CubicFieldDiscriminant49 :=
  isAssociative_of_semigroup

/-- The cubic field `ℚ[x]/(x^3 - x^2 - 2x + 1)` is commutative. -/
theorem isCommutative : IsCommutative CubicFieldDiscriminant49 :=
  isCommutative_of_commMagma

/-- The cubic field `ℚ[x]/(x^3 - x^2 - 2x + 1)` is a separable extension of `ℚ`. -/
theorem isSeparableExtension : IsSeparableExtension ℚ CubicFieldDiscriminant49 :=
  have := (AdjoinRoot.powerBasis irreducible.ne_zero).finite
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- The cubic field `ℚ[x]/(x^3 - x^2 - 2x + 1)` is perfect, being of characteristic `0`. -/
theorem perfectField : PerfectField CubicFieldDiscriminant49 :=
  have : CharZero CubicFieldDiscriminant49 :=
    charZero_of_injective_algebraMap (algebraMap ℚ CubicFieldDiscriminant49).injective
  PerfectField.ofCharZero

/-- In `ℚ[x]/(x^3 - x^2 - 2x + 1)`, with `θ` the class of `x`, the polynomial `x^3 - x^2 - 2x + 1`
is `(x - θ)(x - (2 - θ^2))(x - (θ^2 - θ - 1))`. -/
theorem map_eq_prod :
    (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]).map (algebraMap ℚ CubicFieldDiscriminant49) =
      (X - C (AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]))) *
        (X - C (2 - AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]) ^ 2)) *
        (X - C (AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]) ^ 2 -
          AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]) - 1)) := by
  set θ := AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X])
  have hθ : θ ^ 3 - θ ^ 2 - 2 * θ + 1 = 0 := by
    have := AdjoinRoot.isRoot_root (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X])
    simpa [IsRoot] using this
  rw [prod_X_sub_C_three]
  have e1 : θ + (2 - θ ^ 2) + (θ ^ 2 - θ - 1) = 1 := by ring
  have e2 : θ * (2 - θ ^ 2) + (2 - θ ^ 2) * (θ ^ 2 - θ - 1) + (θ ^ 2 - θ - 1) * θ = -2 := by
    linear_combination (-θ) * hθ
  have e3 : θ * (2 - θ ^ 2) * (θ ^ 2 - θ - 1) = -1 := by
    linear_combination (1 - θ ^ 2) * hθ
  rw [e1, e2, e3]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    map_X, Polynomial.map_one, Polynomial.map_ofNat, map_one, map_neg, map_ofNat]
  ring

/-- The cubic field `ℚ[x]/(x^3 - x^2 - 2x + 1)` is a Galois extension of `ℚ`, being a splitting field
of the separable polynomial `x^3 - x^2 - 2x + 1`. -/
theorem isGaloisExtension : IsGaloisExtension ℚ CubicFieldDiscriminant49 := by
  have : IsSplittingField ℚ CubicFieldDiscriminant49 (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]) :=
    ⟨by rw [map_eq_prod]; exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _),
      by
        refine eq_top_iff.2 ((AdjoinRoot.adjoinRoot_eq_top : Algebra.adjoin ℚ
          {AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X])} = ⊤) ▸
            Algebra.adjoin_mono (Set.singleton_subset_iff.2 ?_))
        rw [mem_rootSet]
        exact ⟨irreducible.ne_zero, (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)⟩⟩
  exact IsGalois.of_separable_splitting_field (p := (X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ[X]))
    irreducible.separable

end Catalogue.CubicFieldDiscriminant49
