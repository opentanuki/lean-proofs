import OpenTanuki.Standard.Exponent
import OpenTanuki.Tensor.Kronecker
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-! Strassen's seven-term decomposition of the `2 × 2` matrix multiplication tensor.
Kronecker products multiply the matrix dimensions after reindexing, and padding embeds
smaller matrix multiplication tensors. These facts give `ω ≤ log₂ 7` over every field. -/

namespace OpenTanuki

namespace Tensor

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Matrix multiplication tensors commute with coefficient ring homomorphisms. -/
theorem matMul_map (f : R →+* S) (m n p : ℕ) :
    (fun i j o => f ((matMul m n p : Tensor _ _ _ R) i j o)) = matMul m n p := by
  funext i j o
  simp [matMul, apply_ite f]

/-- Regroup the row and column indices for a Kronecker product of matrix spaces. -/
def matMulKronIndex (m n m' n' : ℕ) : Fin ((m * m') * (n * n')) → Fin ((m * n) * (m' * n')) :=
  fun x =>
    let (a, b) := finProdFinEquiv.symm x
    let (i, i') := finProdFinEquiv.symm a
    let (j, j') := finProdFinEquiv.symm b
    finProdFinEquiv (finProdFinEquiv (i, j), finProdFinEquiv (i', j'))

private theorem matMulKronIndex_apply {m n m' n' : ℕ}
    (i : Fin m) (i' : Fin m') (j : Fin n) (j' : Fin n') :
    matMulKronIndex m n m' n' (finProdFinEquiv (finProdFinEquiv (i, i'), finProdFinEquiv (j, j'))) =
      finProdFinEquiv (finProdFinEquiv (i, j), finProdFinEquiv (i', j')) := by
  simp [matMulKronIndex]

/-- The Kronecker product of two matrix multiplication tensors gives the tensor for the
products of the corresponding dimensions. -/
theorem matMul_kron_reindex (m n p m' n' p' : ℕ) :
    ((matMul m n p : Tensor _ _ _ R).kron (matMul m' n' p')).reindex
      (matMulKronIndex m n m' n') (matMulKronIndex n p n' p') (matMulKronIndex m p m' p') =
      matMul (m * m') (n * n') (p * p') := by
  funext x y z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨⟨i, i₁⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j, j₁⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨j', j₁'⟩, rfl⟩ := finProdFinEquiv.surjective b'
  obtain ⟨⟨l, l₁⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨i', i₁'⟩, rfl⟩ := finProdFinEquiv.surjective a'
  obtain ⟨⟨l', l₁'⟩, rfl⟩ := finProdFinEquiv.surjective c'
  simp only [reindex, matMulKronIndex_apply, kron_apply, matMul_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have h : (i = i' ∧ i₁ = i₁') ∧ (j = j' ∧ j₁ = j₁') ∧ l = l' ∧ l₁ = l₁' ↔
      (i = i' ∧ j = j' ∧ l = l') ∧ (i₁ = i₁' ∧ j₁ = j₁' ∧ l₁ = l₁') := by
    simp [and_assoc, and_left_comm]
  rw [if_congr h rfl rfl]
  by_cases h₁ : i = i' ∧ j = j' ∧ l = l' <;>
    by_cases h₂ : i₁ = i₁' ∧ j₁ = j₁' ∧ l₁ = l₁' <;> simp [h₁, h₂]

private def paddedMatrixIndex {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N) : Fin (m * n) → Fin (M * N) :=
  fun i => finProdFinEquiv (Fin.castLE hm (finProdFinEquiv.symm i).1,
    Fin.castLE hn (finProdFinEquiv.symm i).2)

private theorem matMul_reindex_padded {m n p M N P : ℕ} (hm : m ≤ M) (hn : n ≤ N) (hp : p ≤ P) :
    (matMul M N P : Tensor _ _ _ R).reindex (paddedMatrixIndex hm hn) (paddedMatrixIndex hn hp)
      (paddedMatrixIndex hm hp) = matMul m n p := by
  funext x y z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [reindex, paddedMatrixIndex, Equiv.symm_apply_apply, matMul_apply, Fin.castLE_inj]

end Tensor

variable {R : Type*} [CommRing R]

/-- Rank is submultiplicative when the corresponding matrix dimensions are multiplied. -/
theorem tensorRank_matMul_mul_le (m n p m' n' p' : ℕ) :
    tensorRank (Tensor.matMul (m * m') (n * n') (p * p') : Tensor _ _ _ R) ≤
      tensorRank (Tensor.matMul m n p : Tensor _ _ _ R) *
        tensorRank (Tensor.matMul m' n' p' : Tensor _ _ _ R) := by
  rw [← Tensor.matMul_kron_reindex]
  exact (tensorRank_reindex_le _ _ _ _).trans (tensorRank_kron_le _ _)

/-- Padding matrices with zeros gives the rank bound for restricting to smaller dimensions. -/
theorem tensorRank_matMul_mono {m n p M N P : ℕ} (hm : m ≤ M) (hn : n ≤ N) (hp : p ≤ P) :
    tensorRank (Tensor.matMul m n p : Tensor _ _ _ R) ≤
      tensorRank (Tensor.matMul M N P : Tensor _ _ _ R) := by
  rw [← Tensor.matMul_reindex_padded hm hn hp]
  exact tensorRank_reindex_le _ _ _ _

private def strassenTerms : List (SparseDecomposition.Term 4 4 4 ℤ) := [
  ⟨[(0, 1), (3, 1)], [(0, 1), (3, 1)], [(0, 1), (3, 1)]⟩,
  ⟨[(2, 1), (3, 1)], [(0, 1)], [(2, 1), (3, -1)]⟩,
  ⟨[(0, 1)], [(1, 1), (3, -1)], [(1, 1), (3, 1)]⟩,
  ⟨[(3, 1)], [(2, 1), (0, -1)], [(0, 1), (2, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(3, 1)], [(0, -1), (1, 1)]⟩,
  ⟨[(2, 1), (0, -1)], [(0, 1), (1, 1)], [(3, 1)]⟩,
  ⟨[(1, 1), (3, -1)], [(2, 1), (3, 1)], [(0, 1)]⟩]

private def strassenInteger : Decomposition (Tensor.matMul 2 2 2 : Tensor _ _ _ ℤ) 7 := by
  rw [← Tensor.toTensor_matMulSparse]
  exact SparseDecomposition.ofCheck strassenTerms (Tensor.matMulSparse 2 2 2) (by decide +kernel)

/-- Strassen's seven-term decomposition over a commutative ring. -/
def strassenDecomposition : Decomposition (Tensor.matMul 2 2 2 : Tensor _ _ _ R) 7 := by
  simpa only [Tensor.matMul_map] using strassenInteger.map (Int.castRingHom R)

/-- The matrix multiplication tensor of size two has rank at most seven. -/
theorem tensorRank_matMul_two_le : tensorRank (Tensor.matMul 2 2 2 : Tensor _ _ _ R) ≤ 7 :=
  tensorRank_le strassenDecomposition

/-- The multiplication tensor for square matrices of size `2 ^ l` has rank at most `7 ^ l`. -/
theorem tensorRank_matMul_two_pow_le (l : ℕ) :
    tensorRank (Tensor.matMul (2 ^ l) (2 ^ l) (2 ^ l) : Tensor _ _ _ R) ≤ 7 ^ l := by
  induction l with
  | zero => simpa using tensorRank_le_mul_left (Tensor.matMul 1 1 1 : Tensor _ _ _ R)
  | succ l ih =>
    rw [pow_succ, pow_succ]
    exact (tensorRank_matMul_mul_le _ _ _ _ _ _).trans (Nat.mul_le_mul ih tensorRank_matMul_two_le)

open Filter
open scoped Topology

variable {F : Type*} [Field F]

private theorem tensorRank_matMul_pos (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) := by
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  have hzero := tensorRank_eq_zero_iff.mp h
  let i : Fin n := ⟨0, hn⟩
  have he := congrFun (congrFun (congrFun hzero (finProdFinEquiv (i, i))) (finProdFinEquiv (i, i)))
    (finProdFinEquiv (i, i))
  simp at he

/-- Every exponent satisfying the rank growth bound is nonnegative. -/
theorem MatMulExponentBound.nonneg {τ : ℝ} (h : MatMulExponentBound F τ) : 0 ≤ τ := by
  by_contra! hneg
  obtain ⟨C, hC⟩ := h
  have hp : Tendsto (fun x : ℝ => x ^ τ) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hneg)
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ τ) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := C)).mul (hp.comp tendsto_natCast_atTop_atTop)
  have he : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ C * (n : ℝ) ^ τ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hpos := tensorRank_matMul_pos (F := F) n hn
    exact (by exact_mod_cast hpos : (1 : ℝ) ≤
      (tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) : ℝ)).trans (hC n hn)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (ge_of_tendsto hlim he)

/-- Strassen's algorithm gives a rank growth bound with exponent `log₂ 7`. -/
theorem matMulExponentBound_strassen (F : Type*) [Field F] : MatMulExponentBound F (Real.logb 2 7) := by
  refine ⟨7, fun n hn => ?_⟩
  let l := (n - 1).log2 + 1
  have hnle : n ≤ 2 ^ l := by
    have h : n - 1 < 2 ^ l := Nat.lt_log2_self
    omega
  have hpad : 2 ^ l ≤ 2 * n := by
    by_cases he : n = 1
    · subst n
      decide
    · have hlog := Nat.log2_self_le (n := n - 1) (by omega)
      change 2 ^ ((n - 1).log2 + 1) ≤ 2 * n
      rw [pow_succ]
      omega
  have hr := (tensorRank_matMul_mono (R := F) hnle hnle hnle).trans
    (tensorRank_matMul_two_pow_le (R := F) l)
  have hbase : (2 : ℝ) ^ Real.logb 2 7 = 7 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  calc
    (tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) : ℝ) ≤ (7 : ℝ) ^ l := by exact_mod_cast hr
    _ = ((2 : ℝ) ^ l) ^ Real.logb 2 7 := by rw [← Real.rpow_pow_comm (by norm_num), hbase]
    _ ≤ (2 * (n : ℝ)) ^ Real.logb 2 7 := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hpad) (Real.logb_nonneg (by norm_num) (by norm_num))
    _ = 7 * (n : ℝ) ^ Real.logb 2 7 := by rw [Real.mul_rpow (by norm_num) (by positivity), hbase]

/-- Strassen's upper bound on the exponent of matrix multiplication. -/
theorem matMulExponent_le_logb_seven (F : Type*) [Field F] : matMulExponent F ≤ Real.logb 2 7 :=
  csInf_le ⟨0, fun _ h => h.nonneg⟩ (matMulExponentBound_strassen F)

end OpenTanuki
