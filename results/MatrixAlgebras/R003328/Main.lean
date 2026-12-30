import Catalogue.Maps.GramProductOfAnUpperTriangularMatrix
import OpenTanuki.Catalogue.QuadraticAlgorithm
import OpenTanuki.Catalogue.QuadraticAlgorithm
import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over the field with three elements, the entries on and above the diagonal of `A Aᵀ` for a upper triangular `4 × 4` matrix `A` are linear combinations of 17 products of linear forms in the entries of `A`. The entries are inner products of rows. Pairing columns, `x y + x' y' = (x + y')(x' + y) - x x' - y y'`, where the products `x x'` within one row are shared by all the entries of that row. -/

namespace MatrixAlgebras.R003328
open OpenTanuki Catalogue MvPolynomial

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The upper triangular matrix of variables. -/
theorem mat (R : Type) [CommRing R] :
    upperOfCoords 4 (X : Fin 10 → MvPolynomial (Fin 10) R) =
      !![X 0, X 1, X 2, X 3; 0, X 4, X 5, X 6; 0, 0, X 7, X 8; 0, 0, 0, X 9] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The entries on and above the diagonal in row-major order. -/
theorem ue {A : Type} (M : Matrix (Fin 4) (Fin 4) A) :
    upperEntries 4 M = ![M 0 0, M 0 1, M 0 2, M 0 3, M 1 1, M 1 2, M 1 3, M 2 2, M 2 3, M 3 3] := by
  funext o; fin_cases o <;> rfl

/-- The entries of the Gram product as explicit quadratic forms. -/
theorem out (R : Type) [CommRing R] : gramProductOfAnUpperTriangularMatrix R 4 =
    ![X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3,
      X 1 * X 4 + X 2 * X 5 + X 3 * X 6,
      X 2 * X 7 + X 3 * X 8,
      X 3 * X 9,
      X 4 * X 4 + X 5 * X 5 + X 6 * X 6,
      X 5 * X 7 + X 6 * X 8,
      X 6 * X 9,
      X 7 * X 7 + X 8 * X 8,
      X 8 * X 9,
      X 9 * X 9] := by
  rw [gramProductOfAnUpperTriangularMatrix, mat, ue]
  funext o; fin_cases o <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The left factors of the 17 products. -/
noncomputable def pa (R : Type) [CommRing R] : Fin 17 → MvPolynomial (Fin 10) R := ![
    X 0 + X 1,
    X 0,
    X 2 + X 3,
    X 2,
    X 2 + X 6,
    X 5,
    X 1,
    X 2 + X 8,
    X 7,
    X 3,
    X 5 + X 6,
    X 4,
    X 5 + X 8,
    X 6,
    X 7 + X 8,
    X 8,
    X 9]

/-- The right factors of the 17 products. -/
noncomputable def pb (R : Type) [CommRing R] : Fin 17 → MvPolynomial (Fin 10) R := ![
    X 0 + X 1,
    X 1,
    X 2 + X 3,
    X 3,
    X 3 + X 5,
    X 6,
    X 4,
    X 3 + X 7,
    X 8,
    X 9,
    X 5 + X 6,
    X 4,
    X 6 + X 7,
    X 9,
    X 7 + X 8,
    X 9,
    X 9]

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

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.StraightLine.quadraticComplexity (Catalogue.gramProductOfAnUpperTriangularMatrix R 4) ≤ 19 := by
  have _hc := hcard
  refine (StraightLine.quadraticComplexity_le (r := 17) ?_).trans (by norm_num)
  refine ⟨pa R, pb R, fun t => ?_, fun t => ?_, ?_⟩
  · fin_cases t <;> simp only [pa] <;> apply_rules [IsHomogeneous.add, IsHomogeneous.sub, IsHomogeneous.neg, isHomogeneous_X, isHomogeneous_C_mul_X]
  · fin_cases t <;> simp only [pb] <;> apply_rules [IsHomogeneous.add, IsHomogeneous.sub, IsHomogeneous.neg, isHomogeneous_X, isHomogeneous_C_mul_X]
  rw [out]
  intro k
  fin_cases k
  · exact mem_span_of_eq _ 1 (by simp) ![1, -2, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)
  · exact mem_span_of_eq _ 1 (by simp) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
      (by simp [Fin.sum_univ_succ, pa, pb] <;> ring)

end MatrixAlgebras.R003328