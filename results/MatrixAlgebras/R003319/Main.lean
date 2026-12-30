import Catalogue.Maps.GramProductOfADenseMatrix
import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! The Gram product of a dense `4 × 4` matrix has a quadratic algorithm with thirty-four products
of linear forms with integer coefficients. -/

namespace MatrixAlgebras.R003319
open OpenTanuki Catalogue MvPolynomial

/-- The linear form `∑ c X_i` of a list of pairs `(i, c)` with integer coefficients `c`. -/
noncomputable def lin {F : Type} [CommRing F] {n : ℕ} (l : List (Fin n × ℤ)) :
    MvPolynomial (Fin n) F :=
  (l.map fun e => (e.2 : MvPolynomial (Fin n) F) * X e.1).sum

theorem lin_isHomogeneous {F : Type} [CommRing F] {n : ℕ} (l : List (Fin n × ℤ)) :
    (lin (F := F) l).IsHomogeneous 1 := by
  induction l with
  | nil => exact isHomogeneous_zero _ _ _
  | cons e l ih =>
    simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
    refine IsHomogeneous.add ?_ ih
    rw [show ((e.2 : ℤ) : MvPolynomial (Fin n) F) = C (e.2 : F) from
      (map_intCast (C : F →+* MvPolynomial (Fin n) F) e.2).symm]
    exact isHomogeneous_C_mul_X _ _

/-- Polynomials that are integer combinations of the products of `r` pairs of integer linear
forms have quadratic complexity at most `r`. -/
theorem quadraticComplexity_le_of_lists {F : Type} [CommRing F] {n d r : ℕ}
    (f : Fin d → MvPolynomial (Fin n) F) (A B : Fin r → List (Fin n × ℤ))
    (Cs : Fin d → List (Fin r × ℤ))
    (h : ∀ k, f k = ((Cs k).map fun e => e.2 • (lin (A e.1) * lin (B e.1))).sum) :
    StraightLine.quadraticComplexity f ≤ r := by
  apply StraightLine.quadraticComplexity_le
  refine ⟨fun t => lin (A t), fun t => lin (B t), fun t => lin_isHomogeneous _,
    fun t => lin_isHomogeneous _, fun k => ?_⟩
  rw [h k]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self e.1)) e.2

/-- The variable `X t`, under another name so that rewriting `X` does not loop. -/
noncomputable def Xs {F : Type} [CommRing F] {n : ℕ} (t : Fin n) : MvPolynomial (Fin n) F := X t

theorem X_eq_sum_ite {F : Type} [CommRing F] {n : ℕ} (t : Fin n) :
    (X t : MvPolynomial (Fin n) F) = ∑ i, if t = i then Xs i else 0 := by
  simp [Xs, Finset.sum_ite_eq]

/-- The first factors of the 34 products. -/
def facA : Fin 34 → List (Fin 16 × ℤ) := ![
  [(1, -1), (2, 1), (3, -1), (7, 1)],
  [(0, 1), (4, -1), (5, -1), (6, 1)],
  [(1, -1), (11, 1)],
  [(5, -1), (8, 1)],
  [(1, 1), (10, 1)],
  [(5, 1), (10, 1)],
  [(10, 1)],
  [(1, 1)],
  [(5, 1)],
  [(1, 1), (2, -1), (3, 1), (6, 1), (7, -1), (10, 1)],
  [(4, 1), (5, 1), (6, -1)],
  [(1, 1), (2, -1), (3, 1)],
  [(0, -1), (2, 1), (4, 1), (5, 1), (6, -1), (10, 1)],
  [(0, 1), (4, -1), (5, -1)],
  [(1, 1), (3, 1), (7, -1)],
  [(0, 1), (7, -1)],
  [(11, 1)],
  [(8, 1)],
  [(1, 1), (2, -1)],
  [(4, 1), (7, -1), (8, 1)],
  [(7, 1)],
  [(5, 1), (6, -1)],
  [(0, 1)],
  [(0, -1), (3, 1), (11, 1)],
  [(1, 1), (8, 1), (9, 1)],
  [(5, 1), (9, 1), (11, 1)],
  [(0, 1)],
  [(1, 1)],
  [(2, 1)],
  [(3, 1)],
  [(12, 1)],
  [(13, 1)],
  [(14, 1)],
  [(15, 1)]]

/-- The second factors of the 34 products. -/
def facB : Fin 34 → List (Fin 16 × ℤ) := ![
  [(7, 1), (10, 1)],
  [(4, 1), (14, 1)],
  [(9, -1), (11, 1), (15, 1)],
  [(8, 1), (12, 1), (13, -1)],
  [(5, -1), (6, -1), (14, 1)],
  [(5, 1), (6, 1), (10, -1)],
  [(5, 1), (6, 1)],
  [(5, 1), (6, 1), (9, -1), (11, 1), (13, -1), (14, -1), (15, 1)],
  [(5, 1), (6, 1), (8, 1), (9, -1), (10, -1), (12, 1), (13, -1)],
  [(10, 1)],
  [(4, 1)],
  [(7, 1)],
  [(14, 1)],
  [(8, 1), (12, 1), (14, 1)],
  [(10, 1), (11, 1), (15, 1)],
  [(8, 1), (15, -1)],
  [(9, -1), (11, 1)],
  [(12, 1), (13, -1)],
  [(6, 1), (7, 1), (14, -1)],
  [(8, 1)],
  [(7, -1), (8, 1), (11, 1)],
  [(4, 1), (6, 1), (10, -1)],
  [(4, -1), (12, 1), (15, 1)],
  [(15, 1)],
  [(13, 1)],
  [(9, 1)],
  [(0, 1)],
  [(1, 1)],
  [(2, 1)],
  [(3, 1)],
  [(12, 1)],
  [(13, 1)],
  [(14, 1)],
  [(15, 1)]]

/-- The coefficients of the products in each output. -/
def outs : Fin 10 → List (Fin 34 × ℤ) := ![
  [(26, 1), (27, 1), (28, 1), (29, 1)],
  [(1, 1), (4, -1), (6, -1), (10, 1), (11, 1), (12, 1), (18, -1)],
  [(0, 1), (2, 1), (11, 1), (14, 1), (15, 1), (16, -1), (20, 1), (23, -1)],
  [(1, 1), (2, -1), (4, -1), (6, -1), (7, -1), (10, 1), (12, 1), (16, 1), (22, 1), (23, 1)],
  [(0, 1), (5, 1), (6, -1), (9, 1), (10, 1), (11, 1), (21, -1)],
  [(0, 1), (3, -1), (5, 1), (6, -1), (8, -1), (9, 1), (11, 1), (17, 1), (19, 1), (20, 1)],
  [(1, 1), (3, 1), (10, 1), (13, -1), (15, 1), (17, -1), (19, -1), (22, 1)],
  [(3, 1), (5, -1), (6, 1), (8, 1), (16, 1), (17, -1), (25, 1)],
  [(2, 1), (4, 1), (6, 1), (7, 1), (16, -1), (17, 1), (24, 1)],
  [(30, 1), (31, 1), (32, 1), (33, 1)]]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 4000000 in
theorem outputs (F : Type) [CommRing F] (k : Fin 10) :
    gramProductOfADenseMatrix F 4 4 k = ((outs k).map fun e => e.2 • (lin (facA e.1) * lin (facB e.1))).sum := by
  fin_cases k
  all_goals simp only [outs, facA, facB, lin, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, zsmul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val]
  all_goals conv_lhs => simp +decide [X_eq_sum_ite, Fin.sum_univ_succ, Fin.sum_univ_zero, map_sum, map_mul, map_add, map_sub, map_neg, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, gramProductOfADenseMatrix, upperEntries, denseOfCoords, -Finset.sum_ite_eq, -Finset.sum_ite_eq', -Finset.sum_boole]
  all_goals simp only [Xs]
  all_goals push_cast
  all_goals ring

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.quadraticComplexity (Catalogue.gramProductOfADenseMatrix R 4 4) ≤ 34 := by
  have _hcard := hcard
  exact (quadraticComplexity_le_of_lists _ facA facB outs (outputs R))

end MatrixAlgebras.R003319