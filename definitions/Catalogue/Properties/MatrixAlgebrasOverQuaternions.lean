import Catalogue.MatrixAlgebrasOverQuaternions
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Artinian.Algebra

/-! The properties of the algebras `M_n(ℍ_R)` of matrices over the quaternions that the record
O000410 asserts. The quaternions `ℍ_R` are Mathlib's `ℍ[R]`, with the basis `1, i, j, k`.

* `M_n(ℍ_R)` is unital, associative, and hence alternative over every commutative ring
  (`isUnital`, `isAssociative`, `isAlternative`), being Mathlib's ring of square matrices over the
  ring `ℍ_R`.
* For `n ≥ 1` over a commutative ring with `2 ≠ 0`, `M_n(ℍ_R)` is not commutative, since the
  scalar matrices `iI` and `jI` satisfy `(iI)(jI) = kI` and `(jI)(iI) = -kI`
  (`not_isCommutative_of_two_ne_zero`), and for `n ≥ 2` it is not commutative over every
  nontrivial commutative ring, since `E_12 E_21 = E_11` and `E_21 E_12 = E_22`
  (`not_isCommutative`).
* When `2 = 0` in `R`, the quaternions commute (`quaternion_mul_comm`), so `M_n(ℍ_R)` is
  commutative for `n ≤ 1` (`isCommutative`).
* Over an ordered field such as `ℝ`, `ℍ_F` is a division ring, so `M_1(ℍ_F) ≅ ℍ_F` is a division
  algebra (`isDivisionAlgebra`), while for `n ≥ 2` the nonzero matrices `E_11` and `E_22` have the
  product `0`, so `M_n(ℍ_R)` is not a division algebra over a nontrivial commutative ring
  (`not_isDivisionAlgebra`).
* Over a field `F` with `2 ≠ 0`, the quaternions are a simple ring
  (`quaternion_isSimpleRing`): a nonzero element `x` of a two-sided ideal gives the nonzero scalar
  `4 re(y) = y - iyi - jyj - kyk` in the ideal for one of `y = x, xi, xj, xk`
  (`four_re_eq`). Hence `M_n(ℍ_F)` is simple for `n ≥ 1` (`isSimple`), by Mathlib's theorem on
  matrix rings over simple rings, and semisimple (`isSemisimple`), since a simple ring of finite
  dimension over a field is semisimple and matrix rings over semisimple rings are semisimple. -/

namespace Catalogue

open OpenTanuki Properties Quaternion

namespace MatrixAlgebrasOverQuaternions

/-- The quaternion unit `i`. -/
private abbrev qi (R : Type*) [CommRing R] : ℍ[R] := ⟨0, 1, 0, 0⟩

/-- The quaternion unit `j`. -/
private abbrev qj (R : Type*) [CommRing R] : ℍ[R] := ⟨0, 0, 1, 0⟩

/-- The quaternion unit `k`. -/
private abbrev qk (R : Type*) [CommRing R] : ℍ[R] := ⟨0, 0, 0, 1⟩

/-- In the quaternions over a commutative ring in which `2 = 0`, any two elements commute. -/
theorem quaternion_mul_comm {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : ℍ[R]) :
    a * b = b * a := by
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul]
  · ring
  · linear_combination (a.imJ * b.imK - a.imK * b.imJ) * h2
  · linear_combination (a.imK * b.imI - a.imI * b.imK) * h2
  · linear_combination (a.imI * b.imJ - a.imJ * b.imI) * h2

/-- In the quaternions over a commutative ring, `4 re(y) = y - iyi - jyj - kyk`. -/
theorem four_re_eq {R : Type*} [CommRing R] (y : ℍ[R]) :
    (((4 : R) * y.re : R) : ℍ[R]) = y - qi R * y * qi R - qj R * y * qj R - qk R * y * qk R := by
  ext <;> simp
  ring

/-- Over a field `F` in which `2 ≠ 0`, the quaternions `ℍ_F` are a simple ring. -/
theorem quaternion_isSimpleRing {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) : IsSimpleRing ℍ[F] := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : ∃ x ∈ I, x ≠ 0
  · right
    obtain ⟨x, hx, hx0⟩ := hI
    have hmem : ∀ y ∈ I, (((4 : F) * y.re : F) : ℍ[F]) ∈ I := fun y hy => by
      rw [four_re_eq]
      exact I.sub_mem (I.sub_mem (I.sub_mem hy (I.mul_mem_right _ _ (I.mul_mem_left _ _ hy)))
        (I.mul_mem_right _ _ (I.mul_mem_left _ _ hy)))
        (I.mul_mem_right _ _ (I.mul_mem_left _ _ hy))
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ I, y.re ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have e0 := hcon x hx
      have e1 := hcon _ (I.mul_mem_right x (qi F) hx)
      have e2 := hcon _ (I.mul_mem_right x (qj F) hx)
      have e3 := hcon _ (I.mul_mem_right x (qk F) hx)
      simp only [re_mul] at e1 e2 e3
      have h1 : x.imI = 0 := by linear_combination -e1
      have h2 : x.imJ = 0 := by linear_combination -e2
      have h3 : x.imK = 0 := by linear_combination -e3
      exact hx0 (Quaternion.ext x 0 e0 h1 h2 h3)
    have hc : (4 : F) * y.re ≠ 0 := mul_ne_zero h4 hy0
    have h1 : (1 : ℍ[F]) = (((4 : F) * y.re)⁻¹ : F) * (((4 : F) * y.re : F) : ℍ[F]) := by
      rw [← coe_mul, inv_mul_cancel₀ hc, coe_one]
    exact (TwoSidedIdeal.one_mem_iff I).1 (h1 ▸ I.mul_mem_left _ _ (hmem y hy))
  · push Not at hI
    exact Or.inl (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (hI x hx))

/-- `M_n(ℍ_R)` is unital, with the identity matrix as its identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (MatrixAlgebrasOverQuaternions n R) :=
  isUnital_of_mulOneClass _

/-- `M_n(ℍ_R)` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (MatrixAlgebrasOverQuaternions n R) :=
  isAssociative_of_semigroup _

/-- `M_n(ℍ_R)` is alternative, since it is associative. -/
theorem isAlternative (n : ℕ) (R : Type*) [CommRing R] :
    IsAlternative (MatrixAlgebrasOverQuaternions n R) :=
  (isAssociative n R).isAlternative

/-- `M_n(ℍ_R)` is not commutative for `n ≥ 1` over every commutative ring in which `2 ≠ 0`: the
scalar matrices `iI` and `jI` satisfy `(iI)(jI) = kI` and `(jI)(iI) = -kI`. -/
theorem not_isCommutative_of_two_ne_zero {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) : ¬IsCommutative (MatrixAlgebrasOverQuaternions n R) := by
  intro h
  have h1 := congrFun (congrFun (isCommutative_iff.1 h (Matrix.diagonal fun _ => qi R)
    (Matrix.diagonal fun _ => qj R)) ⟨0, hn⟩) ⟨0, hn⟩
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq] at h1
  have hk := congrArg QuaternionAlgebra.imK h1
  simp only [imK_mul] at hk
  exact h2 (by linear_combination hk)

/-- `M_n(ℍ_R)` is not commutative for `n ≥ 2` over every nontrivial commutative ring: the matrix
units satisfy `E_12 E_21 = E_11 ≠ E_22 = E_21 E_12`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (MatrixAlgebrasOverQuaternions n R) :=
  Matrix.not_isCommutative (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])

/-- `M_n(ℍ_R)` is commutative for `n ≤ 1` over every commutative ring in which `2 = 0`, such as a
ring of characteristic `2`, since the quaternions then commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (MatrixAlgebrasOverQuaternions n R) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  exact Matrix.isCommutative_of_subsingleton_of_comm (quaternion_mul_comm h2)

/-- `M_n(ℍ_F)` is a division algebra for `n = 1`, that is, for `1 ≤ n ≤ 1`, over every ordered
field `F`, such as `ℝ`, since `M_1(ℍ_F) ≅ ℍ_F` is a division ring. -/
theorem isDivisionAlgebra {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ 1) (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : IsDivisionAlgebra (MatrixAlgebrasOverQuaternions n F) := by
  obtain rfl : n = 1 := le_antisymm hn hn₀
  exact (isDivisionAlgebra_congr (Matrix.uniqueRingEquiv (A := ℍ[F])).toMulEquiv).2
    (isDivisionAlgebra_of_divisionRing ℍ[F])

/-- `M_n(ℍ_R)` is not a division algebra for `n ≥ 2` over every nontrivial commutative ring: the
nonzero matrix units `E_11` and `E_22` have the product `E_11 E_22 = 0`. -/
theorem not_isDivisionAlgebra {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsDivisionAlgebra (MatrixAlgebrasOverQuaternions n R) := by
  intro h
  have hprod : (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 : MatrixAlgebrasOverQuaternions n R) *
      Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]) _
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero hprod with h0 | h0
  · exact Matrix.single_one_ne_zero _ _ h0
  · exact Matrix.single_one_ne_zero _ _ h0

/-- `M_n(ℍ_F)` is simple for `n ≥ 1` over every field `F` in which `2 ≠ 0`, that is, of
characteristic other than `2`. -/
theorem isSimple {n : ℕ} (hn : 0 < n) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsSimple (MatrixAlgebrasOverQuaternions n F) := by
  have : IsSimpleRing ℍ[F] := quaternion_isSimpleRing h2
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact IsSimpleRing.matrix (Fin n) ℍ[F]

/-- `M_n(ℍ_F)` is semisimple over every field `F` in which `2 ≠ 0`, that is, of characteristic
other than `2`. -/
theorem isSemisimple (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsSemisimple (MatrixAlgebrasOverQuaternions n F) := by
  have : IsSimpleRing ℍ[F] := quaternion_isSimpleRing h2
  have : IsArtinianRing ℍ[F] := IsArtinianRing.of_finite F ℍ[F]
  exact inferInstanceAs (IsSemisimpleRing (Matrix (Fin n) (Fin n) ℍ[F]))

end MatrixAlgebrasOverQuaternions

end Catalogue
