import Catalogue.Maps.GramProductOfADiagonalPlusSkewMatrix
import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.FieldTheory.Finite.Basic

/-! Over the field with two elements, the entries on and above the diagonal of `A Aᵀ` for a diagonal-plus-skew `2 × 2` matrix `A` are linear combinations of 4 products of linear forms in the entries of `A`. The off-diagonal entry is `w₀₁ (w₁₁ - w₀₀)`, and the diagonal entries are sums of squares. -/

namespace MatrixAlgebras.R013619
open OpenTanuki Catalogue MvPolynomial

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- The diagonal-plus-skew matrix of variables. -/
theorem mat (R : Type) [CommRing R] :
    diagSkewOfCoords 2 (X : Fin 3 → MvPolynomial (Fin 3) R) =
      !![X 0, X 1; -X 1, X 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The entries on and above the diagonal in row-major order. -/
theorem ue {A : Type} (M : Matrix (Fin 2) (Fin 2) A) :
    upperEntries 2 M = ![M 0 0, M 0 1, M 1 1] := by
  funext o; fin_cases o <;> rfl

set_option maxHeartbeats 4000000 in
/-- The entries of the Gram product as explicit quadratic forms. -/
theorem out (R : Type) [CommRing R] : gramProductOfADiagonalPlusSkewMatrix R 2 =
    ![X 0 * X 0 + X 1 * X 1,
      -X 0 * X 1 + X 1 * X 2,
      X 1 * X 1 + X 2 * X 2] := by
  rw [gramProductOfADiagonalPlusSkewMatrix, mat, ue]
  funext o; fin_cases o <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The left factors of the 4 products. -/
noncomputable def pa (R : Type) [CommRing R] : Fin 4 → MvPolynomial (Fin 3) R := ![
    X 0,
    X 1,
    X 0 - X 2,
    X 2]

/-- The right factors of the 4 products. -/
noncomputable def pb (R : Type) [CommRing R] : Fin 4 → MvPolynomial (Fin 3) R := ![
    X 0,
    X 1,
    X 1,
    X 2]

/-- A polynomial lies in the span of the products when a nonzero multiple of it is an integer
combination of them. -/
theorem mem_span_of_eq {R : Type} [Field R] {N r : ℕ} (P : Fin r → MvPolynomial (Fin N) R)
    (d : ℤ) (hd : (d : R) ≠ 0) (c : Fin r → ℤ) {q : MvPolynomial (Fin N) R}
    (h : (d : MvPolynomial (Fin N) R) * q = ∑ t, (c t : MvPolynomial (Fin N) R) * P t) :
    q ∈ Submodule.span R (Set.range P) := by
  have hq : q = (d : R)⁻¹ • ∑ t, (c t : R) • P t := by
    rw [eq_inv_smul_iff₀ hd]
    simp only [smul_eq_C_mul, map_intCast]
    exact h
  rw [hq]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))

/-- The combination of the products for the entry of index 0. -/
def c0 : Fin 4 → ℤ := ![1, 1, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 0 times 1 is the combination `c0` of the products. -/
theorem o0 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 3) R) * (X 0 * X 0 + X 1 * X 1) =
      ∑ t, ((c0 t : ℤ) : MvPolynomial (Fin 3) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c0] <;> ring

/-- The combination of the products for the entry of index 1. -/
def c1 : Fin 4 → ℤ := ![0, 0, -1, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 1 times 1 is the combination `c1` of the products. -/
theorem o1 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 3) R) * (-X 0 * X 1 + X 1 * X 2) =
      ∑ t, ((c1 t : ℤ) : MvPolynomial (Fin 3) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c1] <;> ring

/-- The combination of the products for the entry of index 2. -/
def c2 : Fin 4 → ℤ := ![0, 1, 0, 1]

set_option maxHeartbeats 2000000 in
/-- The entry of index 2 times 1 is the combination `c2` of the products. -/
theorem o2 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 3) R) * (X 1 * X 1 + X 2 * X 2) =
      ∑ t, ((c2 t : ℤ) : MvPolynomial (Fin 3) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c2] <;> ring

set_option maxHeartbeats 4000000 in
theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.quadraticComplexity (Catalogue.gramProductOfADiagonalPlusSkewMatrix R 2) ≤ 4 := by
  have _hc := hcard
  apply StraightLine.quadraticComplexity_le
  refine ⟨pa R, pb R, fun t => ?_, fun t => ?_, ?_⟩
  · fin_cases t <;> simp only [pa] <;> apply_rules [IsHomogeneous.add, IsHomogeneous.sub, IsHomogeneous.neg, isHomogeneous_X, isHomogeneous_C_mul_X]
  · fin_cases t <;> simp only [pb] <;> apply_rules [IsHomogeneous.add, IsHomogeneous.sub, IsHomogeneous.neg, isHomogeneous_X, isHomogeneous_C_mul_X]
  rw [out]
  intro k
  fin_cases k
  · exact mem_span_of_eq _ 1 (by simp) c0 (o0 R)
  · exact mem_span_of_eq _ 1 (by simp) c1 (o1 R)
  · exact mem_span_of_eq _ 1 (by simp) c2 (o2 R)

end MatrixAlgebras.R013619