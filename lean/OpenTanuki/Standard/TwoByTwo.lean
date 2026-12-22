import OpenTanuki.Bilinear.MatrixUnits
import OpenTanuki.Standard.Strassen
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Multiplication of a `2 × 2` matrix by a `2 × p` matrix. The matrix unit bound
gives the lower bound `7 * p ≤ 2 * R`. The upper bound uses Strassen's decomposition
on pairs of columns and the four-term decomposition on a single column. -/

namespace OpenTanuki

open Finset Matrix Module

variable {F : Type*} [Field F] {p r : ℕ}

private def ofVec {R : Type*} {m n : ℕ} (v : Vec (m * n) R) : Matrix (Fin m) (Fin n) R :=
  fun i j => v (finProdFinEquiv (i, j))

private def matrixForm {m n : ℕ} (a : Vec (m * n) F) : Matrix (Fin m) (Fin n) F →ₗ[F] F where
  toFun A := dot a (vecOfMatrix A)
  map_add' A B := by simp [dot, vecOfMatrix, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by simp [dot, vecOfMatrix, Finset.mul_sum, smul_eq_mul, mul_left_comm]

private theorem eval_decomposition {m n : ℕ} (d : Decomposition (Tensor.matMul m n p) r)
    (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F) :
    ∑ t, (matrixForm (d.a t) A * matrixForm (d.b t) B) • ofVec (d.c t) = A * B := by
  have h := (d.eval_eq (vecOfMatrix A) (vecOfMatrix B)).symm
  rw [Tensor.eval_matMul] at h
  funext i j
  have he := congrFun h (finProdFinEquiv (i, j))
  simpa [ofVec, matrixForm, vecOfMatrix, Matrix.sum_apply, smul_eq_mul] using he

private def transLeft (s : F) : Matrix (Fin 2) (Fin 2) F := Matrix.transvection 1 0 s

private def transRight (s : F) : Matrix (Fin 2) (Fin 2) F := Matrix.transvection 0 1 (s ^ 2)

private def unit (i j : Fin 2) : Matrix (Fin 2) (Fin 2) F := Matrix.single i j 1

private def unitDegree (ij : Fin 2 × Fin 2) : ℕ := ij.1.val + 2 * ij.2.val

private theorem unitDegree_injective : Function.Injective unitDegree := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi := i.isLt
  have hj := j.isLt
  have hi' := i'.isLt
  have hj' := j'.isLt
  simp only [unitDegree] at h
  apply Prod.ext
  · change i = i'
    apply Fin.ext
    omega
  · change j = j'
    apply Fin.ext
    omega

private theorem transUnit_entry (s : F) (ij : Fin 2 × Fin 2) :
    (transLeft s * unit 0 0 * transRight s : Matrix (Fin 2) (Fin 2) F) ij.1 ij.2 = s ^ unitDegree ij := by
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [transLeft, transRight, unit, unitDegree, Matrix.transvection, Matrix.single,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, pow_succ, mul_assoc]

private theorem exists_transUnit [Infinite F] {ι : Type*} [Fintype ι] (a : ι → Vec (2 * 2) F)
    (ha : ∀ t, a t ≠ 0) :
    ∃ s : F, ∀ t, matrixForm (a t) (transLeft s * unit 0 0 * transRight s) ≠ 0 := by
  classical
  let f (t : ι) : Polynomial F := ∑ ij : Fin 2 × Fin 2,
    Polynomial.monomial (unitDegree ij) (a t (finProdFinEquiv ij))
  have hne (t : ι) : f t ≠ 0 := by
    intro h
    apply ha t
    funext x
    obtain ⟨ij, rfl⟩ := finProdFinEquiv.surjective x
    have he := congrArg (fun q : Polynomial F => q.coeff (unitDegree ij)) h
    simpa [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, unitDegree_injective.eq_iff] using he
  have hprod : (∏ t, f t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hne t)
  obtain ⟨s, hs⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hprod).exists
  rw [Polynomial.eval_prod] at hs
  refine ⟨s, fun t => ?_⟩
  have he : matrixForm (a t) (transLeft s * unit 0 0 * transRight s) = (f t).eval s := by
    change dot (a t) (vecOfMatrix (transLeft s * unit 0 0 * transRight s)) = _
    rw [dot, ← Equiv.sum_comp finProdFinEquiv]
    simp [f, Polynomial.eval_finsetSum, vecOfMatrix, transUnit_entry, mul_comm]
  rw [he]
  exact Finset.prod_ne_zero_iff.mp hs t (Finset.mem_univ _)

private def bottomRow (F : Type*) [Field F] (p : ℕ) : Vec p F →ₗ[F] Matrix (Fin 2) (Fin p) F where
  toFun v := fun i j => if i = 1 then v j else 0
  map_add' x y := by
    funext i j
    change (if i = 1 then (x + y) j else 0) =
      (if i = 1 then x j else 0) + (if i = 1 then y j else 0)
    by_cases h : i = 1 <;> simp [h]
  map_smul' c x := by
    funext i j
    change (if i = 1 then (c • x) j else 0) = c • (if i = 1 then x j else 0)
    by_cases h : i = 1 <;> simp [h]

private theorem bottomRow_injective : Function.Injective (bottomRow F p) := by
  intro x y h
  funext j
  have he := congrFun (congrFun h 1) j
  change (if (1 : Fin 2) = 1 then x j else 0) = (if (1 : Fin 2) = 1 then y j else 0) at he
  simpa using he

private theorem twice_le_of_normalized {ι : Type*} [Fintype ι]
    (a : ι → Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (b : ι → Matrix (Fin 2) (Fin p) F →ₗ[F] F)
    (c : ι → Matrix (Fin 2) (Fin p) F)
    (h : ∀ A B, ∑ t, (a t A * b t B) • c t = A * B) (hunit : ∀ t, a t (unit 0 0) ≠ 0) :
    7 * p ≤ 2 * Fintype.card ι := by
  let U := LinearMap.range (bottomRow F p)
  have htop (B : Matrix (Fin 2) (Fin p) F) (hB : B ∈ U) (j : Fin p) : B 0 j = 0 := by
    obtain ⟨v, rfl⟩ := hB
    change (if (0 : Fin 2) = 1 then v j else 0) = 0
    simp
  have hdim : finrank F U = p := by
    rw [LinearMap.finrank_range_of_inj bottomRow_injective, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let g := mulLeftLinearMap (Fin p) F (unit (F := F) 0 1)
  have hbound := rank_bound_of_matrix_units (K := F) a b c (fun A B => A * B) h 1
    (fun B hB => by simpa using hB) (unit (F := F) 0 0) (unit 0 1) (unit 1 0) hunit U g
    (fun B hB => by
      funext i j
      fin_cases i <;> simp [unit, Matrix.mul_apply, Fin.sum_univ_two, htop B hB])
    (fun B hB => by
      funext i j
      fin_cases i <;> simp [unit, Matrix.mul_apply, Fin.sum_univ_two, htop B hB])
    (fun B _ => by
      change unit 0 1 * B = unit 0 0 * (unit 0 1 * B)
      rw [← Matrix.mul_assoc]
      simp [unit, Matrix.single_mul_single_same])
    (fun B hB C _ he => by
      funext i j
      fin_cases i
      · exact htop B hB j
      · have hj := congrFun (congrFun he 1) j
        simpa [g, unit, Matrix.mul_apply, Fin.sum_univ_two] using hj)
  simp only [hdim, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at hbound
  omega

private theorem twice_le_of_decomposition [Infinite F] (d : Decomposition (Tensor.matMul (R := F) 2 2 p) r) :
    7 * p ≤ 2 * r := by
  classical
  let ι := {t : Fin r // d.a t ≠ 0}
  obtain ⟨s, hs⟩ := exists_transUnit (fun t : ι => d.a t.val) (fun t => t.prop)
  let L := transLeft s
  let Li := transLeft (-s)
  let M := transRight s
  let Mi : Matrix (Fin 2) (Fin 2) F := Matrix.transvection 0 1 (-(s ^ 2))
  have hL : Li * L = 1 := by
    simp [Li, L, transLeft, Matrix.transvection_mul_transvection_same]
  have hM : M * Mi = 1 := by
    simp [M, Mi, transRight, Matrix.transvection_mul_transvection_same]
  let a (t : ι) := matrixForm (d.a t.val) ∘ₗ mulRightLinearMap (Fin 2) F M ∘ₗ
    mulLeftLinearMap (Fin 2) F L
  let b (t : ι) := matrixForm (d.b t.val) ∘ₗ mulLeftLinearMap (Fin p) F Mi
  let c (t : ι) := Li * ofVec (d.c t.val)
  have hdec (A : Matrix (Fin 2) (Fin 2) F) (B : Matrix (Fin 2) (Fin p) F) :
      ∑ t, (a t A * b t B) • c t = A * B := by
    have he := congrArg (mulLeftLinearMap (Fin p) F Li)
      (eval_decomposition d (L * A * M) (Mi * B))
    simp only [map_sum, map_smul, mulLeftLinearMap_apply] at he
    have hmul : Li * (L * A * M * (Mi * B)) = A * B := by
      rw [Matrix.mul_assoc (L * A) M, ← Matrix.mul_assoc M Mi, hM, Matrix.one_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc Li L, hL, Matrix.one_mul]
    rw [hmul] at he
    let term (t : Fin r) := (matrixForm (d.a t) (L * A * M) * matrixForm (d.b t) (Mi * B)) • (Li * ofVec (d.c t))
    change (∑ t : ι, term t.val) = A * B
    rw [← Finset.sum_subtype (univ.filter fun t => d.a t ≠ 0) (p := fun t => d.a t ≠ 0)
      (by simp) term, Finset.sum_filter_of_ne]
    · exact he
    · intro t _ ht hzero
      exact ht (by simp [term, matrixForm, dot, hzero])
  have h := twice_le_of_normalized a b c hdec hs
  have hcard : Fintype.card ι ≤ r := (Fintype.card_subtype_le _).trans (by simp)
  exact h.trans (Nat.mul_le_mul_left 2 hcard)

/-- Shitov's lower bound for the matrix multiplication tensor `⟨2, 2, p⟩` over any field. -/
theorem seven_mul_le_twice_tensorRank_matMul_two_two (p : ℕ) :
    7 * p ≤ 2 * tensorRank (Tensor.matMul 2 2 p : Tensor _ _ _ F) := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank (Tensor.matMul 2 2 p : Tensor _ _ _ F)
  let f := algebraMap F (AlgebraicClosure F)
  have d' : Decomposition (Tensor.matMul 2 2 p : Tensor _ _ _ (AlgebraicClosure F))
      (tensorRank (Tensor.matMul 2 2 p : Tensor _ _ _ F)) := by
    simpa only [Tensor.matMul_map] using d.map f
  exact twice_le_of_decomposition d'

section Columns

variable {R : Type*} [CommRing R] {m n u v s : ℕ}

private def splitColumns (h u v : ℕ) (i : Fin (h * (u + v))) : Fin (h * u) ⊕ Fin (h * v) :=
  let ij := finProdFinEquiv.symm i
  Fin.addCases (fun j => Sum.inl (finProdFinEquiv (ij.1, j)))
    (fun j => Sum.inr (finProdFinEquiv (ij.1, j))) ij.2

private theorem splitColumns_left (i : Fin m) (j : Fin u) :
    splitColumns m u v (finProdFinEquiv (i, Fin.castAdd v j)) = Sum.inl (finProdFinEquiv (i, j)) := by
  simp [splitColumns]

private theorem splitColumns_right (i : Fin m) (j : Fin v) :
    splitColumns m u v (finProdFinEquiv (i, Fin.natAdd u j)) = Sum.inr (finProdFinEquiv (i, j)) := by
  simp [splitColumns]

private def columnBlocks (T : Tensor (m * n) (n * u) (m * u) R)
    (S : Tensor (m * n) (n * v) (m * v) R) : Tensor (m * n) (n * (u + v)) (m * (u + v)) R :=
  fun i j o => match splitColumns n u v j, splitColumns m u v o with
    | .inl j, .inl o => T i j o
    | .inr j, .inr o => S i j o
    | _, _ => 0

private theorem castAdd_ne_natAdd (i : Fin u) (j : Fin v) : Fin.castAdd v i ≠ Fin.natAdd u j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem natAdd_ne_castAdd (i : Fin u) (j : Fin v) : Fin.natAdd u j ≠ Fin.castAdd v i :=
  (castAdd_ne_natAdd i j).symm

private theorem columnBlocks_matMul (m n u v : ℕ) :
    columnBlocks (Tensor.matMul m n u) (Tensor.matMul m n v) = (Tensor.matMul m n (u + v) : Tensor _ _ _ R) := by
  funext i j o
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective o
  refine Fin.addCases (fun x => ?_) (fun x => ?_) c <;>
    refine Fin.addCases (fun y => ?_) (fun y => ?_) c' <;>
    simp [columnBlocks, splitColumns_left, splitColumns_right, Tensor.matMul_apply,
      castAdd_ne_natAdd, natAdd_ne_castAdd]

/-- Combine matrix multiplication decompositions along disjoint column blocks. -/
def Decomposition.matMul_add_right (d : Decomposition (Tensor.matMul (R := R) m n u) r)
    (e : Decomposition (Tensor.matMul (R := R) m n v) s) :
    Decomposition (Tensor.matMul (R := R) m n (u + v)) (r + s) := by
  rw [← columnBlocks_matMul]
  refine ⟨Fin.append d.a e.a,
    Fin.append (fun t j => (splitColumns n u v j).elim (d.b t) (fun _ => 0))
      (fun t j => (splitColumns n u v j).elim (fun _ => 0) (e.b t)),
    Fin.append (fun t o => (splitColumns m u v o).elim (d.c t) (fun _ => 0))
      (fun t o => (splitColumns m u v o).elim (fun _ => 0) (e.c t)), fun i j o => ?_⟩
  rw [Fin.sum_univ_add]
  cases hj : splitColumns n u v j <;> cases ho : splitColumns m u v o <;>
    simp [columnBlocks, hj, ho, d.coefficients, e.coefficients]

/-- Matrix multiplication rank is subadditive in the number of columns of the right factor. -/
theorem tensorRank_matMul_add_right_le (m n u v : ℕ) :
    tensorRank (Tensor.matMul m n (u + v) : Tensor _ _ _ R) ≤
      tensorRank (Tensor.matMul m n u : Tensor _ _ _ R) + tensorRank (Tensor.matMul m n v : Tensor _ _ _ R) := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank (Tensor.matMul m n u : Tensor _ _ _ R)
  obtain ⟨e⟩ := hasDecomposition_tensorRank (Tensor.matMul m n v : Tensor _ _ _ R)
  exact tensorRank_le (d.matMul_add_right e)

/-- Multiplying a `2 × p` matrix by a `2 × 2` matrix on the left uses at most `⌈7p/2⌉` terms. -/
theorem tensorRank_matMul_two_two_le (p : ℕ) :
    tensorRank (Tensor.matMul 2 2 p : Tensor _ _ _ R) ≤ (7 * p + 1) / 2 := by
  induction p using Nat.twoStepInduction with
  | zero => simpa using tensorRank_le_mul_right (Tensor.matMul 2 2 0 : Tensor _ _ _ R)
  | one => simpa using tensorRank_le_mul_right (Tensor.matMul 2 2 1 : Tensor _ _ _ R)
  | more p ih _ =>
    have h := (tensorRank_matMul_add_right_le (R := R) 2 2 p 2).trans
      (Nat.add_le_add ih (tensorRank_matMul_two_le (R := R)))
    omega

end Columns

/-- The rank of `⟨2, 2, p⟩` is `⌈7p/2⌉` over every field. -/
theorem tensorRank_matMul_two_two (p : ℕ) :
    tensorRank (Tensor.matMul 2 2 p : Tensor _ _ _ F) = (7 * p + 1) / 2 := by
  have hl := seven_mul_le_twice_tensorRank_matMul_two_two (F := F) p
  have hu := tensorRank_matMul_two_two_le (R := F) p
  omega

end OpenTanuki
