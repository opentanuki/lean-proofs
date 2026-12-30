import Catalogue.Maps.GramProductOfADiagonalPlusSkewMatrix
import OpenTanuki.Catalogue.QuadraticAlgorithm
import OpenTanuki.Catalogue.QuadraticAlgorithm
import OpenTanuki.Catalogue.QuadraticAlgorithm
import OpenTanuki.Catalogue.QuadraticAlgorithm
import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.FieldTheory.Finite.Basic

/-! Over the field with two elements, the entries on and above the diagonal of `A Aᵀ` for a diagonal-plus-skew `4 × 4` matrix `A` are linear combinations of 19 products of linear forms in the entries of `A`. In characteristic `2`, a diagonal entry, a sum of squares, is the square of the sum of its row. For complementary index pairs `{p, q}` and `{r, s}`, the sum `C_pq + C_rs` contains one product of two linear forms. -/

namespace MatrixAlgebras.R013621
open OpenTanuki Catalogue MvPolynomial

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- The diagonal-plus-skew matrix of variables. -/
theorem mat (R : Type) [CommRing R] :
    diagSkewOfCoords 4 (X : Fin 10 → MvPolynomial (Fin 10) R) =
      !![X 0, X 1, X 2, X 3; -X 1, X 4, X 5, X 6; -X 2, -X 5, X 7, X 8; -X 3, -X 6, -X 8, X 9] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The entries on and above the diagonal in row-major order. -/
theorem ue {A : Type} (M : Matrix (Fin 4) (Fin 4) A) :
    upperEntries 4 M = ![M 0 0, M 0 1, M 0 2, M 0 3, M 1 1, M 1 2, M 1 3, M 2 2, M 2 3, M 3 3] := by
  funext o; fin_cases o <;> rfl

set_option maxHeartbeats 4000000 in
/-- The entries of the Gram product as explicit quadratic forms. -/
theorem out (R : Type) [CommRing R] : gramProductOfADiagonalPlusSkewMatrix R 4 =
    ![X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3,
      -X 0 * X 1 + X 1 * X 4 + X 2 * X 5 + X 3 * X 6,
      -X 0 * X 2 - X 1 * X 5 + X 2 * X 7 + X 3 * X 8,
      -X 0 * X 3 - X 1 * X 6 - X 2 * X 8 + X 3 * X 9,
      X 1 * X 1 + X 4 * X 4 + X 5 * X 5 + X 6 * X 6,
      X 1 * X 2 - X 4 * X 5 + X 5 * X 7 + X 6 * X 8,
      X 1 * X 3 - X 4 * X 6 - X 5 * X 8 + X 6 * X 9,
      X 2 * X 2 + X 5 * X 5 + X 7 * X 7 + X 8 * X 8,
      X 2 * X 3 + X 5 * X 6 - X 7 * X 8 + X 8 * X 9,
      X 3 * X 3 + X 6 * X 6 + X 8 * X 8 + X 9 * X 9] := by
  rw [gramProductOfADiagonalPlusSkewMatrix, mat, ue]
  funext o; fin_cases o <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The left factors of the 19 products. -/
noncomputable def pa (R : Type) [CommRing R] : Fin 19 → MvPolynomial (Fin 10) R := ![
    X 0 + X 1 + X 2 + X 3,
    X 2 + X 6,
    X 2,
    X 5,
    X 0 - X 4,
    X 1 + X 8,
    X 1,
    X 5,
    X 0 - X 7,
    X 1 - X 8,
    X 1,
    X 6,
    X 0 - X 9,
    X 1 - X 4 - X 5 - X 6,
    X 4 - X 7,
    X 4 - X 9,
    X 2 + X 5 - X 7 - X 8,
    X 7 - X 9,
    X 3 + X 6 + X 8 - X 9]

/-- The right factors of the 19 products. -/
noncomputable def pb (R : Type) [CommRing R] : Fin 19 → MvPolynomial (Fin 10) R := ![
    X 0 + X 1 + X 2 + X 3,
    X 3 + X 5,
    X 3,
    X 6,
    X 1,
    X 3 - X 5,
    X 3,
    X 8,
    X 2,
    X 2 - X 6,
    X 2,
    X 8,
    X 3,
    X 1 - X 4 - X 5 - X 6,
    X 5,
    X 6,
    X 2 + X 5 - X 7 - X 8,
    X 8,
    X 3 + X 6 + X 8 - X 9]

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
def c0 : Fin 19 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 0 times 1 is the combination `c0` of the products. -/
theorem o0 (R : Type) [CommRing R] (h2 : (2 : MvPolynomial (Fin 10) R) = 0) :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3) =
      ∑ t, ((c0 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c0] <;> linear_combination (-X 0 * X 1 - X 0 * X 2 - X 0 * X 3 - X 1 * X 2 - X 1 * X 3 - X 2 * X 3) * h2

/-- The combination of the products for the entry of index 1. -/
def c1 : Fin 19 → ℤ := ![0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 1 times 1 is the combination `c1` of the products. -/
theorem o1 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (-X 0 * X 1 + X 1 * X 4 + X 2 * X 5 + X 3 * X 6) =
      ∑ t, ((c1 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c1] <;> ring

/-- The combination of the products for the entry of index 2. -/
def c2 : Fin 19 → ℤ := ![0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 2 times 1 is the combination `c2` of the products. -/
theorem o2 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (-X 0 * X 2 - X 1 * X 5 + X 2 * X 7 + X 3 * X 8) =
      ∑ t, ((c2 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c2] <;> ring

/-- The combination of the products for the entry of index 3. -/
def c3 : Fin 19 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 3 times 1 is the combination `c3` of the products. -/
theorem o3 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (-X 0 * X 3 - X 1 * X 6 - X 2 * X 8 + X 3 * X 9) =
      ∑ t, ((c3 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c3] <;> ring

/-- The combination of the products for the entry of index 4. -/
def c4 : Fin 19 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 4 times 1 is the combination `c4` of the products. -/
theorem o4 (R : Type) [CommRing R] (h2 : (2 : MvPolynomial (Fin 10) R) = 0) :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (X 1 * X 1 + X 4 * X 4 + X 5 * X 5 + X 6 * X 6) =
      ∑ t, ((c4 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c4] <;> linear_combination (X 1 * X 4 + X 1 * X 5 + X 1 * X 6 - X 4 * X 5 - X 4 * X 6 - X 5 * X 6) * h2

/-- The combination of the products for the entry of index 5. -/
def c5 : Fin 19 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 5 times 1 is the combination `c5` of the products. -/
theorem o5 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (X 1 * X 2 - X 4 * X 5 + X 5 * X 7 + X 6 * X 8) =
      ∑ t, ((c5 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c5] <;> ring

/-- The combination of the products for the entry of index 6. -/
def c6 : Fin 19 → ℤ := ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 6 times 1 is the combination `c6` of the products. -/
theorem o6 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (X 1 * X 3 - X 4 * X 6 - X 5 * X 8 + X 6 * X 9) =
      ∑ t, ((c6 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c6] <;> ring

/-- The combination of the products for the entry of index 7. -/
def c7 : Fin 19 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 7 times 1 is the combination `c7` of the products. -/
theorem o7 (R : Type) [CommRing R] (h2 : (2 : MvPolynomial (Fin 10) R) = 0) :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (X 2 * X 2 + X 5 * X 5 + X 7 * X 7 + X 8 * X 8) =
      ∑ t, ((c7 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c7] <;> linear_combination (-X 2 * X 5 + X 2 * X 7 + X 2 * X 8 + X 5 * X 7 + X 5 * X 8 - X 7 * X 8) * h2

/-- The combination of the products for the entry of index 8. -/
def c8 : Fin 19 → ℤ := ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]

set_option maxHeartbeats 2000000 in
/-- The entry of index 8 times 1 is the combination `c8` of the products. -/
theorem o8 (R : Type) [CommRing R] :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (X 2 * X 3 + X 5 * X 6 - X 7 * X 8 + X 8 * X 9) =
      ∑ t, ((c8 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c8] <;> ring

/-- The combination of the products for the entry of index 9. -/
def c9 : Fin 19 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

set_option maxHeartbeats 2000000 in
/-- The entry of index 9 times 1 is the combination `c9` of the products. -/
theorem o9 (R : Type) [CommRing R] (h2 : (2 : MvPolynomial (Fin 10) R) = 0) :
    ((1 : ℤ) : MvPolynomial (Fin 10) R) * (X 3 * X 3 + X 6 * X 6 + X 8 * X 8 + X 9 * X 9) =
      ∑ t, ((c9 t : ℤ) : MvPolynomial (Fin 10) R) * (pa R t * pb R t) := by
  simp [Fin.sum_univ_succ, pa, pb, c9] <;> linear_combination (-X 3 * X 6 - X 3 * X 8 + X 3 * X 9 - X 6 * X 8 + X 6 * X 9 + X 8 * X 9) * h2

set_option maxHeartbeats 4000000 in
theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.quadraticComplexity (Catalogue.gramProductOfADiagonalPlusSkewMatrix R 4) ≤ 22 := by
  have h2R : (2 : R) = 0 := by
    have h := FiniteField.cast_card_eq_zero R
    rw [hcard] at h
    exact_mod_cast h
  have h2 : (2 : MvPolynomial (Fin 10) R) = 0 := by
    rw [← map_ofNat C 2, h2R, map_zero]
  refine (StraightLine.quadraticComplexity_le (r := 19) ?_).trans (by norm_num)
  refine ⟨pa R, pb R, fun t => ?_, fun t => ?_, ?_⟩
  · fin_cases t <;> simp only [pa] <;> apply_rules [IsHomogeneous.add, IsHomogeneous.sub, IsHomogeneous.neg, isHomogeneous_X, isHomogeneous_C_mul_X]
  · fin_cases t <;> simp only [pb] <;> apply_rules [IsHomogeneous.add, IsHomogeneous.sub, IsHomogeneous.neg, isHomogeneous_X, isHomogeneous_C_mul_X]
  rw [out]
  intro k
  fin_cases k
  · exact mem_span_of_eq _ 1 (by simp) c0 (o0 R h2)
  · exact mem_span_of_eq _ 1 (by simp) c1 (o1 R)
  · exact mem_span_of_eq _ 1 (by simp) c2 (o2 R)
  · exact mem_span_of_eq _ 1 (by simp) c3 (o3 R)
  · exact mem_span_of_eq _ 1 (by simp) c4 (o4 R h2)
  · exact mem_span_of_eq _ 1 (by simp) c5 (o5 R)
  · exact mem_span_of_eq _ 1 (by simp) c6 (o6 R)
  · exact mem_span_of_eq _ 1 (by simp) c7 (o7 R h2)
  · exact mem_span_of_eq _ 1 (by simp) c8 (o8 R)
  · exact mem_span_of_eq _ 1 (by simp) c9 (o9 R h2)

end MatrixAlgebras.R013621