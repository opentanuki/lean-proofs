import Catalogue.NaturalMaps.InvolutionsNorms
import Catalogue.Tests.FieldNormsTraces

/-! Checks of the conjugations, norms, and the complex trace of `Catalogue.NaturalMaps.InvolutionsNorms`
against their records, with values computed by hand: the conjugation of the Cayley-Dickson loop
algebra is the inversion of the loop (`[q*] [q] = [e_0]` for every element of `Q_3` and `Q_4`), the
conjugates of basis elements carry the signs of the records, and the norms take the values
`∑ x_q²`, `a_0² + 2(a_0a_3 - a_1a_2) ε_1ε_2`, `x_∅²`, and `∑_S ε(S) x_S²` at sample points; for every
element `x` of `R[Q_8]` the norm is the coefficient of `e_1` in `x x*`, and for every hyper-dual
number `x` the norm gives the coordinates of `x x*`, both computed with the algebra's product; the
trace of `3 + 5i` over `ℚ` is `6`. -/

namespace Catalogue.Tests.InvolutionsNorms

open Catalogue OpenTanuki MvPolynomial Module Finset

/-- The conjugate of every element of the Cayley-Dickson loop `Q_3` is its inverse. -/
example : ∀ a : Fin (2 ^ (3 + 1)),
    CayleyDicksonLoops.ofIndex (cayleyDicksonLoopInverseIndex 3 a) * CayleyDicksonLoops.ofIndex a =
      1 := by
  decide

/-- The conjugate of every element of the Cayley-Dickson loop `Q_4` is its inverse. -/
example : ∀ a : Fin (2 ^ (4 + 1)),
    CayleyDicksonLoops.ofIndex (cayleyDicksonLoopInverseIndex 4 a) * CayleyDicksonLoops.ofIndex a =
      1 := by
  decide

/-- In `R[Q_2]`, `[e_1]* = [-e_1]`, the basis element of index `5`. -/
example : cayleyDicksonLoopAlgebraConjugation 2 ℤ (CayleyDicksonLoopAlgebras.basis 2 ℤ 1) =
    CayleyDicksonLoopAlgebras.basis 2 ℤ 5 := by
  rw [cayleyDicksonLoopAlgebraConjugation, Basis.constr_basis]
  rfl

/-- In `R[Q_2]`, `[-e_0]* = [-e_0]`, the basis element of index `4`. -/
example : cayleyDicksonLoopAlgebraConjugation 2 ℤ (CayleyDicksonLoopAlgebras.basis 2 ℤ 4) =
    CayleyDicksonLoopAlgebras.basis 2 ℤ 4 := by
  rw [cayleyDicksonLoopAlgebraConjugation, Basis.constr_basis]
  rfl

/-- The norm of `x = [e_0] + 2[e_1] + 3[-e_0] + 4[-e_1]` in `R[Q_1]` is `1 + 4 + 9 + 16 = 30`. -/
example : eval (fun a : Fin (2 ^ (1 + 1)) => ((a : ℕ) + 1 : ℤ))
    (cayleyDicksonLoopAlgebraNorm 1 ℤ 0) = 30 := by
  simp [cayleyDicksonLoopAlgebraNorm, Fin.sum_univ_succ]

/-- In `R[Q_8]`, the conjugate of `e_i` is `e_{-i}`: `i⁻¹ = -i`. -/
example : groupAlgebraConjugationForTheQuaternionGroup ℤ
    (MonoidAlgebra.single (QuaternionGroup.a 1) 1) = MonoidAlgebra.single (QuaternionGroup.a 3) 1 := by
  rw [groupAlgebraConjugationForTheQuaternionGroup, GroupTheory.invol_apply]
  rfl

/-- In `R[Q_8]`, the conjugate of `e_j` is `e_{-j}`: `j⁻¹ = -j`. -/
example : groupAlgebraConjugationForTheQuaternionGroup ℤ
    (MonoidAlgebra.single (QuaternionGroup.xa 0) 1) = MonoidAlgebra.single (QuaternionGroup.xa 2) 1 := by
  rw [groupAlgebraConjugationForTheQuaternionGroup, GroupTheory.invol_apply]
  rfl

/-- The norm of the element of `R[Q_8]` with coordinates `1, 2, …, 8` is `1 + 4 + ⋯ + 64 = 204`. -/
example : eval (fun a : Fin 8 => ((a : ℕ) + 1 : ℤ)) (groupAlgebraNormForTheQuaternionGroup ℤ 0) =
    204 := by
  simp [groupAlgebraNormForTheQuaternionGroup, Fin.sum_univ_succ]

/-- For every element `x` of `R[Q_8]` over a commutative ring `R`, the norm `∑_g x_g²` evaluated at
the coordinates of `x` is the coefficient of `e_1` in `x x*`, computed with the product of `R[Q_8]`
and the conjugation `e_g ↦ e_{g⁻¹}`. -/
example (R : Type*) [CommRing R] (x : QuaternionGroupAlgebra R) :
    eval ((QuaternionGroupAlgebra.basis R).repr x) (groupAlgebraNormForTheQuaternionGroup R 0) =
      (QuaternionGroupAlgebra.basis R).repr
        (x * groupAlgebraConjugationForTheQuaternionGroup R x) 0 := by
  have hrepr (y : QuaternionGroupAlgebra R) (t : Fin 8) :
      (QuaternionGroupAlgebra.basis R).repr y t = y.coeff (QuaternionGroupAlgebra.element t) := by
    rw [QuaternionGroupAlgebra.basis, Module.Basis.repr_reindex_apply]
    rfl
  have hconj (g : QuaternionGroup 2) :
      (groupAlgebraConjugationForTheQuaternionGroup R x).coeff g = x.coeff g⁻¹ := by
    simp [groupAlgebraConjugationForTheQuaternionGroup, GroupTheory.invol]
  simp only [groupAlgebraNormForTheQuaternionGroup, map_sum, map_pow, eval_X, hrepr]
  rw [show QuaternionGroupAlgebra.element 0 = 1 from rfl, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp only [hconj, mul_one, inv_inv, ← pow_two]
  exact Equiv.sum_comp QuaternionGroupAlgebra.order.symm (fun g => x.coeff g ^ 2)

/-- The hyper-dual conjugate of `ε_1` is `-ε_1`. -/
example : hyperDualConjugation ℤ (HyperDualNumbers.basis ℤ 1) = -HyperDualNumbers.basis ℤ 1 := by
  rw [hyperDualConjugation, Hypercomplex.diagonalMap, Basis.constr_basis]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  exact neg_one_smul ℤ _

/-- The hyper-dual conjugate of `ε_1ε_2` is `ε_1ε_2`. -/
example : hyperDualConjugation ℤ (HyperDualNumbers.basis ℤ 3) = HyperDualNumbers.basis ℤ 3 := by
  rw [hyperDualConjugation, Hypercomplex.diagonalMap, Basis.constr_basis]
  simp only [Matrix.cons_val]
  exact one_smul ℤ _

/-- For `x = 1 + 2ε_1 + 3ε_2 + 4ε_1ε_2`, `x x* = (1 + 2ε_1 + 3ε_2 + 4ε_1ε_2)(1 - 2ε_1 - 3ε_2 +
4ε_1ε_2) = 1 - 4ε_1ε_2`. -/
example : (fun o => eval ![1, 2, 3, 4] (hyperDualNorm ℤ o)) = ![1, 0, 0, -4] := by
  funext o
  fin_cases o <;> simp [hyperDualNorm]

/-- For every hyper-dual number `x` over a commutative ring `R`, the norm evaluated at the
coordinates of `x` gives the coordinates of `x x*`, computed with the product of the hyper-dual
numbers and the conjugation; the coordinate `0` is the coefficient of `1` in `x x*`. -/
example (R : Type*) [CommRing R] (x : HyperDualNumbers R) (o : Fin 4) :
    eval ((HyperDualNumbers.basis R).repr x) (hyperDualNorm R o) =
      (HyperDualNumbers.basis R).repr (x * hyperDualConjugation R x) o := by
  have hconj (k : Fin 4) : hyperDualConjugation R x k = ![1, -1, -1, 1] k * x k :=
    Hypercomplex.diagonalMap_structAlg_apply _ x k
  let c := hyperDualConjugation R x
  show eval (fun k => x k) (hyperDualNorm R o) = (x * c) o
  rw [HyperDualNumbers.mul_eq_product]
  change _ = ![x 0 * c 0, x 0 * c 1 + x 1 * c 0, x 0 * c 2 + x 2 * c 0,
    x 0 * c 3 + x 1 * c 2 + x 2 * c 1 + x 3 * c 0] o
  fin_cases o <;> simp [hyperDualNorm, c, hconj] <;> ring

/-- In `Λ(R^2)`, the conjugate of `e_1 e_2` (index `3`, `k = 2`) is `(-1)^3 e_1 e_2 = -e_1 e_2`. -/
example : exteriorAlgebraConjugation 2 ℤ (ExteriorAlgebras.basis 2 ℤ 3) =
    -ExteriorAlgebras.basis 2 ℤ 3 := by
  rw [exteriorAlgebraConjugation, Basis.constr_basis]
  have h : (univ.filter fun s : Fin 2 => ((3 : Fin (2 ^ 2)) : ℕ).testBit s).card = 2 := by decide
  simp only [h]
  norm_num
  exact neg_one_smul ℤ _

/-- The squared norm of the element of `Λ(R^2)` with coordinates `2, 3, 4, 5` is `2² = 4`. -/
example : eval (fun a : Fin (2 ^ 2) => ((a : ℕ) + 2 : ℤ)) (exteriorAlgebraSquaredNorm 2 ℤ 0) = 4 := by
  simp [exteriorAlgebraSquaredNorm]

/-- In `Λ^even(R^3)`, the conjugate of the basis element of index `1`, a blade of two elements, is
its negative. -/
example : evenExteriorAlgebraConjugation 3 ℤ (EvenExteriorAlgebras.basis 3 ℤ 1) =
    -EvenExteriorAlgebras.basis 3 ℤ 1 := by
  rw [evenExteriorAlgebraConjugation, Basis.constr_basis]
  have h : (univ.filter fun s : Fin 3 => (Blade.even 3 ((1 : Fin (2 ^ (3 - 1))) : ℕ)).testBit s).card
      = 2 := by decide
  simp only [h]
  norm_num
  exact neg_one_smul ℤ _

/-- In `Cl_{1,3}(R)`, the conjugate of `e_1 e_2` (index `3`, `k = 2`) is its negative. -/
example : diracAlgebraConjugation ℤ (DiracAlgebra.basis ℤ 3) = -DiracAlgebra.basis ℤ 3 := by
  rw [diracAlgebraConjugation, cliffordConjugation, DiracAlgebra.basis, Basis.constr_basis]
  have h : (univ.filter fun s : Fin (1 + 3) => ((3 : Fin (2 ^ (1 + 3))) : ℕ).testBit s).card = 2 := by
    decide
  simp only [h]
  norm_num
  exact neg_one_smul ℤ _

/-- In `Cl_{1,3}(R)`, the conjugate of `e_1 e_2 e_3` (index `7`, `k = 3`) is itself. -/
example : diracAlgebraConjugation ℤ (DiracAlgebra.basis ℤ 7) = DiracAlgebra.basis ℤ 7 := by
  rw [diracAlgebraConjugation, cliffordConjugation, DiracAlgebra.basis, Basis.constr_basis]
  have h : (univ.filter fun s : Fin (1 + 3) => ((7 : Fin (2 ^ (1 + 3))) : ℕ).testBit s).card = 3 := by
    decide
  simp only [h]
  norm_num
  exact one_smul ℤ _

/-- In `Cl_{1,3}(R)`, the squared norm of `e_2` (index `2`), a generator of square `-1`, is `-1`. -/
example : eval (Pi.single 2 1) (diracAlgebraSquaredNorm ℤ 0) = -1 := by
  simp only [diracAlgebraSquaredNorm, cliffordSquaredNorm, map_sum, map_mul, eval_C, map_pow,
    eval_X]
  rw [Finset.sum_eq_single 2 (fun b _ hb => by simp [hb]) (by simp)]
  have h : (univ.filter fun x : Fin (1 + 3) => 1 ≤ (x : ℕ) ∧ Nat.testBit 2 x = true).card = 1 := by
    decide
  simp
  rw [h]
  norm_num

/-- The trace of `3 + 5i` over `ℚ` is `2 · 3 = 6`. -/
example : complexTrace ℚ (algebraMap ℚ _ 3 + 5 • AdjoinRoot.root _) 0 = 6 := by
  have hmon : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).Monic := by monicity!
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
  rw [complexTrace, FieldNormsTraces.traceForm_eq_trace, map_add, map_nsmul,
    Algebra.trace_algebraMap_of_basis (ComplexNumbers.basis ℚ),
    FieldNormsTraces.trace_root hmon (by rw [hdeg]; norm_num), hdeg]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  norm_num

end Catalogue.Tests.InvolutionsNorms
