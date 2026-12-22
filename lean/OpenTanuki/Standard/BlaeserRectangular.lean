import OpenTanuki.Polynomial.BilinearZero
import OpenTanuki.Standard.BlaeserWitness
import OpenTanuki.Standard.Strassen
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Bläser's lower bound for `⟨n,m,n⟩` with `3 ≤ n ≤ m`. The row-column zero needed
for the substitution argument is taken over a field extension of the decomposition. -/

namespace OpenTanuki

open Finset Module

universe u

variable {F : Type u} [Field F]

private def matrixVecEquiv (F : Type u) [Field F] (p q : ℕ) :
    Matrix (Fin p) (Fin q) F ≃ₗ[F] Vec (p * q) F where
  toFun := vecOfMatrix
  invFun := fun v i j => v (finProdFinEquiv (i, j))
  left_inv A := Matrix.ext fun i j => by simp [vecOfMatrix]
  right_inv v := funext fun i => congrArg v (finProdFinEquiv.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def linearVecEquiv (F : Type u) [Field F] (p q : ℕ) :
    ((Fin q → F) →ₗ[F] (Fin p → F)) ≃ₗ[F] Vec (p * q) F :=
  Matrix.toLin'.symm.trans (matrixVecEquiv F p q)

private theorem linearVecEquiv_toLin' {p q : ℕ} (A : Matrix (Fin p) (Fin q) F) :
    (linearVecEquiv F p q) (Matrix.toLin' A) = vecOfMatrix A := by
  rw [linearVecEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

private noncomputable def coefficientForm (F : Type u) [Field F] (p q : ℕ) :
    Vec (p * q) F ≃ₗ[F] Dual F ((Fin q → F) →ₗ[F] (Fin p → F)) :=
  (dotProductEquiv F (Fin (p * q))).trans (linearVecEquiv F p q).dualMap

private theorem decomposition_composition {n m r : ℕ}
    (d : Decomposition (Tensor.matMul n m n : Tensor _ _ _ F) r) :
    ∀ (A : (Fin m → F) →ₗ[F] (Fin n → F)) (B : (Fin n → F) →ₗ[F] (Fin m → F)),
      A.comp B = ∑ i, ((coefficientForm F n m (d.a i)) A * (coefficientForm F m n (d.b i)) B) •
        (linearVecEquiv F n n).symm (d.c i) := by
  intro A B
  obtain ⟨A, rfl⟩ := Matrix.toLin'.surjective A
  obtain ⟨B, rfl⟩ := Matrix.toLin'.surjective B
  apply (linearVecEquiv F n n).injective
  rw [← Matrix.toLin'_mul, linearVecEquiv_toLin', map_sum]
  rw [← Tensor.eval_matMul, d.eval_eq]
  funext o
  simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  change dot (d.a i) (vecOfMatrix A) * dot (d.b i) (vecOfMatrix B) * d.c i o =
    dot (d.a i) ((linearVecEquiv F n m) (Matrix.toLin' A)) *
      dot (d.b i) ((linearVecEquiv F m n) (Matrix.toLin' B)) * d.c i o
  simp only [linearVecEquiv_toLin']

private def mapMatMulDecomposition {K : Type u} [Field K] {n m r : ℕ} (f : F →+* K)
    (d : Decomposition (Tensor.matMul n m n : Tensor _ _ _ F) r) :
    Decomposition (Tensor.matMul n m n : Tensor _ _ _ K) r where
  a := fun i => f ∘ d.a i
  b := fun i => f ∘ d.b i
  c := fun i => f ∘ d.c i
  coefficients i j k := by
    have h := congrFun (congrFun (congrFun (Tensor.matMul_map f n m n) i) j) k
    exact h.symm.trans ((d.map f).coefficients i j k)

/-- Bläser's rectangular matrix multiplication bound, over any field. -/
theorem tensorRank_matMul_blaeser_rectangular (F : Type u) [Field F] (n m : ℕ)
    (hn : 3 ≤ n) (hm : n ≤ m) :
    2 * (n * m) + 2 * n - m - 2 ≤ tensorRank (Tensor.matMul n m n : Tensor _ _ _ F) := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    let N := n + 1
    let M := N * m
    let r := 2 * M + 2 * N - m - 3
    by_contra! hbad
    change 2 * M + 2 * N - m - 2 > tensorRank (Tensor.matMul N m N : Tensor _ _ _ F) at hbad
    obtain ⟨d⟩ := (hasDecomposition_tensorRank (Tensor.matMul N m N : Tensor _ _ _ F)).mono
      (show tensorRank (Tensor.matMul N m N : Tensor _ _ _ F) ≤ r by dsimp [r]; omega)
    let f := coefficientForm F N m
    let a := fun i => f (d.a i)
    have hN : 3 ≤ N := hn
    have hNm : N ≤ m := hm
    have hX : finrank F (Fin N → F) = N := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hY : finrank F (Fin m → F) = m := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have : Nontrivial (Fin N → F) := Module.nontrivial_of_finrank_pos (show 0 < finrank F (Fin N → F) by omega)
    have htop : termSpan (F := F) a univ = ⊤ := by
      apply Submodule.span_eq_top_of_ne_zero
      intro A hA
      obtain ⟨i, hi⟩ : ∃ i, a i A ≠ 0 := by
        by_contra! h
        exact hA (composition_left_forms_detect (decomposition_composition d) A h)
      exact ⟨a i, ⟨i, mem_univ i, rfl⟩, hi⟩
    obtain ⟨S, hS, hSli, hSspan⟩ := termSpan.exists_basis_subset (F := F) a univ
    rw [htop] at hSspan
    have hSc := termSpan.finrank_eq_card hSli
    rw [hSspan, finrank_top, Subspace.dual_finrank_eq, Module.finrank_linearMap, hY, hX, mul_comm m N] at hSc
    have hM : m + 1 ≤ M := by
      have h := Nat.mul_le_mul_right m (show 2 ≤ N by omega)
      change 2 * m ≤ M at h
      omega
    obtain ⟨W, hW, hWc⟩ := exists_subset_card_eq (show 2 * N - 2 ≤ (univ \ S).card by
      rw [card_sdiff_of_subset hS, card_univ, Fintype.card_fin, ← hSc]
      change 2 * N - 2 ≤ r - M
      dsimp [r]
      omega)
    let eW := (Fintype.equivFin W).trans (finCongr (show Fintype.card W = 2 * n by
      rw [Fintype.card_coe, hWc]; change 2 * (n + 1) - 2 = _; omega))
    let C (i : Fin r) : Matrix (Fin N) (Fin N) F := fun j k => d.c i (finProdFinEquiv (j, k))
    obtain ⟨K, hK, hFK, x, y, hx, hy, hzero⟩ := exists_bilinear_common_zero_extension
      (fun i => C (eW.symm i)) (le_refl (2 * n))
    let : Field K := hK
    let : Algebra F K := hFK
    let d' := mapMatMulDecomposition (algebraMap F K) d
    let f' := coefficientForm K N m
    let a' := fun i => f' (d'.a i)
    let c' := fun i => (linearVecEquiv K N N).symm (d'.c i)
    have hLI : LinearIndependent F (fun i : S => d.a i) := LinearIndependent.of_comp f.toLinearMap hSli
    have hLImap : LinearIndependent K (fun i : S => d'.a i) :=
      linearIndependent_algebraMap_comp_iff.mpr hLI
    have hSli' : LinearIndepOn K a' (S : Set (Fin r)) := hLImap.map' f'.toLinearMap
      (LinearMap.ker_eq_bot.mpr f'.injective)
    have hX' : finrank K (Fin N → K) = N := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hY' : finrank K (Fin m → K) = m := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hSsp' : termSpan (F := K) a' S = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [termSpan.finrank_eq_card hSli', Subspace.dual_finrank_eq, Module.finrank_linearMap,
        hY', hX', mul_comm m N, ← hSc]
    obtain ⟨e, he⟩ := exists_evalEquiv_of_basis a' S hSli' hSsp'
    let row := dotProductEquiv K (Fin N) x
    have hrow : row ≠ 0 := fun hz => hx ((dotProductEquiv K (Fin N)).injective
      (hz.trans ((dotProductEquiv K (Fin N)).map_zero).symm))
    have hz : ∀ i ∈ W, row (c' i y) = 0 := by
      intro i hi
      have h := hzero (eW ⟨i, hi⟩)
      have hval : c' i = Matrix.toLin' ((algebraMap F K).mapMatrix (C i)) := by
        change (linearVecEquiv K N N).symm (d'.c i) = _
        apply (linearVecEquiv K N N).injective
        rw [LinearEquiv.apply_symm_apply, linearVecEquiv_toLin']
        funext j
        obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
        rw [vecOfMatrix, Equiv.symm_apply_apply]
        rfl
      rw [hval]
      change (∑ a, x a * (∑ b, algebraMap F K (C i a b) * y b)) = 0
      simp_rw [mul_sum, ← mul_assoc]
      simpa only [Equiv.symm_apply_apply] using h
    exact composition_not_short_of_common_zero hN hNm hX' hY' hX' (decomposition_composition d')
      S W (disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (hW hj)).2 hi)) hWc e he
      row y hrow hy hz (by rw [Fintype.card_fin])

end OpenTanuki
