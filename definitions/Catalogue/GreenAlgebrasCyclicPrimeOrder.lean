import Catalogue.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Block

/-! The Green algebras of the cyclic groups of prime order and their maps: O000125 (Green algebras
of cyclic groups of prime order), M000325 (Green algebra multiplication), and M000689 (Green
algebra squaring).

The polynomials `U_m(x/2)` are Mathlib's rescaled Chebyshev polynomials `Chebyshev.S R m`, with
`S_0 = 1`, `S_1 = x`, and `S_{m+2} = x S_{m+1} - S_m`. The algebra is the quotient
`R[x]/((x - 2) U_{p-1}(x/2))`, Mathlib's `AdjoinRoot`, with the basis `v_m := U_{m-1}(x/2)` for
`1 ≤ m ≤ p`, which is indexed here by `i = m - 1 ∈ Fin p`, so that the basis element of index `i`
is the class of `S_i`. It is obtained from the basis `1, x, …, x^{p-1}` through the upper
unitriangular matrix of the coefficients of `S_0, …, S_{p-1}`. -/

namespace Catalogue

open OpenTanuki Module Polynomial

/-- The polynomial `S_m = U_m(x/2)` has degree at most `m` and coefficient `1` at `x^m`, so it is
monic of degree `m`. -/
theorem chebyshevS_natDegree_le_and_coeff (R : Type*) [CommRing R] :
    ∀ m : ℕ, (Chebyshev.S R m).natDegree ≤ m ∧ (Chebyshev.S R m).coeff m = 1
  | 0 => by simp [Chebyshev.S_zero]
  | 1 => ⟨by rw [Nat.cast_one, Chebyshev.S_one]; exact natDegree_X_le, by simp [Chebyshev.S_one]⟩
  | m + 2 => by
    obtain ⟨h1, h1'⟩ := chebyshevS_natDegree_le_and_coeff R (m + 1)
    obtain ⟨h0, -⟩ := chebyshevS_natDegree_le_and_coeff R m
    have e : Chebyshev.S R ((m + 2 : ℕ) : ℤ) =
        X * Chebyshev.S R ((m + 1 : ℕ) : ℤ) - Chebyshev.S R (m : ℤ) := by
      push_cast
      exact Chebyshev.S_add_two R m
    rw [e]
    have hX : (X * Chebyshev.S R ((m + 1 : ℕ) : ℤ)).natDegree ≤ m + 2 :=
      natDegree_mul_le.trans ((add_le_add natDegree_X_le h1).trans (by omega))
    refine ⟨(natDegree_sub_le_of_le hX h0).trans (by omega), ?_⟩
    rw [coeff_sub, show m + 2 = m + 1 + 1 from rfl, coeff_X_mul, h1',
      coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

/-- The defining polynomial `(x - 2) U_{p-1}(x/2)` of the Green algebra. -/
noncomputable def GreenAlgebrasCyclicPrimeOrder.modulus (p : ℕ) (R : Type*) [CommRing R] : R[X] :=
  (X - C 2) * Chebyshev.S R ((p - 1 : ℕ) : ℤ)

/-- The defining polynomial has degree at most `p`. -/
theorem GreenAlgebrasCyclicPrimeOrder.modulus_degree_le (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] : (GreenAlgebrasCyclicPrimeOrder.modulus p R).degree ≤ p := by
  have hp := (Fact.out : p.Prime).one_le
  refine degree_le_of_natDegree_le (natDegree_mul_le.trans ?_)
  have h1 : (X - C (2 : R)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
  have h2 := (chebyshevS_natDegree_le_and_coeff R (p - 1)).1
  omega

/-- The coefficient of `x^p` in the defining polynomial is `1`, so it is monic of degree `p`. -/
theorem GreenAlgebrasCyclicPrimeOrder.modulus_coeff (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] : (GreenAlgebrasCyclicPrimeOrder.modulus p R).coeff p = 1 := by
  have hp := (Fact.out : p.Prime).one_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [GreenAlgebrasCyclicPrimeOrder.modulus, coeff_X_sub_C_mul, Nat.add_sub_cancel,
    (chebyshevS_natDegree_le_and_coeff R q).2,
    coeff_eq_zero_of_natDegree_lt ((chebyshevS_natDegree_le_and_coeff R q).1.trans_lt (by omega)),
    mul_zero, sub_zero]

/-- The Green algebra `A_p(R) := R[x]/((x - 2) U_{p-1}(x/2))` of the cyclic group of prime order
`p`, with coefficients in a commutative ring `R`. -/
abbrev GreenAlgebrasCyclicPrimeOrder (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Type _ :=
  AdjoinRoot (GreenAlgebrasCyclicPrimeOrder.modulus p R)

/-- The basis `1, x, …, x^{p-1}` of `A_p(R)`. -/
noncomputable def GreenAlgebrasCyclicPrimeOrder.powerBasis (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] : Basis (Fin p) R (GreenAlgebrasCyclicPrimeOrder p R) :=
  monicQuotientBasis _ p (GreenAlgebrasCyclicPrimeOrder.modulus_degree_le p R)
    (GreenAlgebrasCyclicPrimeOrder.modulus_coeff p R)

/-- The matrix whose column `i` holds the coefficients of `S_i = U_i(x/2)` in `1, x, …, x^{p-1}`. -/
noncomputable def GreenAlgebrasCyclicPrimeOrder.coeffMatrix (p : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin p) (Fin p) R :=
  Matrix.of fun j i => (Chebyshev.S R (i : ℕ)).coeff j

/-- The matrix of coefficients is upper unitriangular, so its determinant is `1`. -/
theorem GreenAlgebrasCyclicPrimeOrder.det_coeffMatrix (p : ℕ) (R : Type*) [CommRing R] :
    (GreenAlgebrasCyclicPrimeOrder.coeffMatrix p R).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => (chebyshevS_natDegree_le_and_coeff R i).2
  · intro j i hij
    exact coeff_eq_zero_of_natDegree_lt ((chebyshevS_natDegree_le_and_coeff R i).1.trans_lt hij)

/-- The basis `v_1, …, v_p` of `A_p(R)` with `v_m := U_{m-1}(x/2)`; the element of index `i` is
`v_{i+1}`, the class of `S_i`. -/
noncomputable def GreenAlgebrasCyclicPrimeOrder.basis (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] : Basis (Fin p) R (GreenAlgebrasCyclicPrimeOrder p R) :=
  (Pi.basisFun R (Fin p)).map
    ((Matrix.toLinearEquiv' (GreenAlgebrasCyclicPrimeOrder.coeffMatrix p R)
      (Matrix.invertibleOfIsUnitDet _ (by
        rw [GreenAlgebrasCyclicPrimeOrder.det_coeffMatrix]; exact isUnit_one))).trans
      (GreenAlgebrasCyclicPrimeOrder.powerBasis p R).equivFun.symm)

/-- The basis element of index `i` is `v_{i+1} = U_i(x/2)`, the class of `S_i`. -/
theorem GreenAlgebrasCyclicPrimeOrder.basis_apply (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    (i : Fin p) : GreenAlgebrasCyclicPrimeOrder.basis p R i =
      AdjoinRoot.mk (GreenAlgebrasCyclicPrimeOrder.modulus p R) (Chebyshev.S R (i : ℕ)) := by
  simp only [GreenAlgebrasCyclicPrimeOrder.basis, Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.trans_apply, Basis.equivFun_symm_apply, GreenAlgebrasCyclicPrimeOrder.powerBasis,
    monicQuotientBasis_apply]
  conv_rhs => rw [as_sum_range' (Chebyshev.S R (i : ℕ)) p
    ((chebyshevS_natDegree_le_and_coeff R i).1.trans_lt i.isLt)]
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  exact congrArg (fun r => AdjoinRoot.of _ r * AdjoinRoot.root _ ^ (j : ℕ))
    (congrFun (Matrix.mulVec_single_one (GreenAlgebrasCyclicPrimeOrder.coeffMatrix p R) i) j)

/-- Green algebra multiplication `(a, b) ↦ ab`, the product of polynomials reduced modulo
`(x - 2) U_{p-1}(x/2)`. -/
noncomputable def greenAlgebraMultiplication (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    GreenAlgebrasCyclicPrimeOrder p R →ₗ[R] GreenAlgebrasCyclicPrimeOrder p R →ₗ[R]
      GreenAlgebrasCyclicPrimeOrder p R :=
  LinearMap.mul R (GreenAlgebrasCyclicPrimeOrder p R)

/-- Green algebra squaring `a ↦ a^2 mod (x - 2) U_{p-1}(x/2)`: the coordinates of `a^2` in the
basis `v_1, …, v_p` as polynomials in the coordinates of `a`. -/
noncomputable def greenAlgebraSquaring (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Fin p → MvPolynomial (Fin p) R :=
  diagonalPolynomial (GreenAlgebrasCyclicPrimeOrder.basis p R)
    (GreenAlgebrasCyclicPrimeOrder.basis p R) (LinearMap.mul R (GreenAlgebrasCyclicPrimeOrder p R))

end Catalogue
