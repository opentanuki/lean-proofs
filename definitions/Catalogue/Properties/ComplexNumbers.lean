import Catalogue.Properties.Families.CayleyDicksonAlgebras
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the complex numbers `R[i]/(i^2 + 1)` that the record O000304 asserts.

* The complex numbers are a commutative ring, so they are unital, associative, and commutative
  over every commutative ring (`isUnital`, `isAssociative`, `isCommutative`).
* Their structure tensor in the basis `1, i` is that of the Cayley-Dickson algebra `A_1`, so they
  are isomorphic to `A_1` (`cayleyDicksonEquiv`) and form a division algebra, hence a field, over
  every formally real field, such as the real numbers (`isDivisionAlgebra`, `isField`).
* Over a field in which `2 ≠ 0`, `(a + bi)^2 = 0` forces `a = b = 0`, so the complex numbers are
  reduced and therefore semisimple (`isSemisimple`); over a field in which `2 = 0`,
  `(1 + i)^2 = 2i = 0` with `1 + i ≠ 0`, so they are not semisimple (`not_isSemisimple`). -/

namespace Catalogue

open OpenTanuki Properties Polynomial

namespace ComplexNumbers

/-- The complex numbers over a commutative ring `R` are isomorphic to the Cayley-Dickson algebra
`A_1` over `R`, by the map that sends `e_0, e_1` to `1, i`. -/
noncomputable def cayleyDicksonEquiv (R : Type*) [CommRing R] :
    CayleyDicksonAlgebras 1 R ≃+* ComplexNumbers R :=
  ringEquivOfBasis (ComplexNumbers.basis R) (CayleyDicksonAlgebras.structureTensor_complexNumbers R)

/-- The complex numbers are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (ComplexNumbers R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The complex numbers are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (ComplexNumbers R) :=
  isAssociative_iff.2 mul_assoc

/-- The complex numbers are commutative over every commutative ring. -/
theorem isCommutative (R : Type*) [CommRing R] : Properties.IsCommutative (ComplexNumbers R) :=
  isCommutative_iff.2 mul_comm

/-- The complex numbers are a division algebra over every formally real field, such as the real
numbers. -/
theorem isDivisionAlgebra (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsDivisionAlgebra (ComplexNumbers F) :=
  (isDivisionAlgebra_congr (cayleyDicksonEquiv F).toMulEquiv).1
    (CayleyDicksonAlgebras.isDivisionAlgebra (by norm_num) F)

/-- The complex numbers are a field over every formally real field, such as the real numbers. -/
theorem isField (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsField (ComplexNumbers F) := by
  obtain ⟨hnt, hdiv⟩ := isDivisionAlgebra F
  refine ⟨hnt.exists_pair_ne, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨b, hb⟩ := (hdiv a ha).1.2 1
  exact ⟨b, hb⟩

/-- The class `i` of `X` satisfies `i i = -1`. -/
theorem root_mul_root (R : Type*) [CommRing R] :
    AdjoinRoot.root (X ^ 2 + 1 : R[X]) * AdjoinRoot.root (X ^ 2 + 1 : R[X]) =
      AdjoinRoot.of (X ^ 2 + 1 : R[X]) (-1) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : R[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
  rw [map_neg, map_one]
  linear_combination h

/-- Over a field `K` in which `2 ≠ 0`, the complex numbers are semisimple. -/
theorem isSemisimple {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Properties.IsSemisimple (ComplexNumbers K) := by
  have : Module.Finite K (ComplexNumbers K) := Module.Finite.of_basis (ComplexNumbers.basis K)
  exact isSemisimple_of_mul_self_eq_zero K fun x hx =>
    AdjoinRootTwo.eq_zero_of_mul_self_eq_zero (by compute_degree!) (by simp [coeff_one]) h2
      (neg_ne_zero.2 one_ne_zero) (root_mul_root K) x hx

/-- Over a field `K` in which `2 = 0`, the complex numbers are not semisimple: `(1 + i)^2 = 0`. -/
theorem not_isSemisimple {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    ¬Properties.IsSemisimple (ComplexNumbers K) := by
  have hdeg : (X ^ 2 + 1 : K[X]).degree ≤ 2 := by compute_degree!
  have hcoeff : (X ^ 2 + 1 : K[X]).coeff 2 = 1 := by simp [coeff_one]
  refine not_isSemisimple_of_mul_self_eq_zero
    (x := AdjoinRoot.of (X ^ 2 + 1 : K[X]) 1 + AdjoinRoot.of (X ^ 2 + 1 : K[X]) 1 *
      AdjoinRoot.root (X ^ 2 + 1 : K[X])) ?_ ?_
  · rw [Ne, AdjoinRootTwo.add_mul_root_eq_zero hdeg hcoeff]
    exact fun h => one_ne_zero h.1
  · have e : (AdjoinRoot.of (X ^ 2 + 1 : K[X]) 1 + AdjoinRoot.of (X ^ 2 + 1 : K[X]) 1 *
        AdjoinRoot.root (X ^ 2 + 1 : K[X])) * (AdjoinRoot.of (X ^ 2 + 1 : K[X]) 1 +
        AdjoinRoot.of (X ^ 2 + 1 : K[X]) 1 * AdjoinRoot.root (X ^ 2 + 1 : K[X])) =
        AdjoinRoot.of (X ^ 2 + 1 : K[X]) (1 + -1) + AdjoinRoot.of (X ^ 2 + 1 : K[X]) 2 *
          AdjoinRoot.root (X ^ 2 + 1 : K[X]) := by
      have hr := root_mul_root K
      simp only [map_one, one_mul, map_add, map_neg, map_ofNat] at hr ⊢
      linear_combination hr
    rw [e, AdjoinRootTwo.add_mul_root_eq_zero hdeg hcoeff]
    exact ⟨add_neg_cancel 1, h2⟩

end ComplexNumbers

end Catalogue
