import Catalogue.ZeroSchurAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast

namespace ZeroSchurAlgebras.R022880
open OpenTanuki Catalogue

/-! The basis of the (0-)Schur algebra `S(n, r)` is indexed by the `n × n` matrices of
nonnegative integers with entry sum `r`; by stars and bars there are `C(n^2 + r - 1, r)` of them
for `n ≥ 1`. A bilinear map on a space of dimension `D` has rank at most `D^2`. -/

theorem listSum_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The number of words of length `k + 1` over `0, …, R` with letter sum `s` satisfies the
recursion of stars and bars. -/
theorem countP_words_succ (R k s : ℕ) (hs : s ≤ R) :
    (words (List.range (R + 1)) (k + 1)).countP (fun A => A.sum == s) =
      ∑ t ∈ Finset.range (s + 1), (words (List.range (R + 1)) k).countP (fun A => A.sum == t) := by
  have h1 : (words (List.range (R + 1)) (k + 1)).countP (fun A => A.sum == s) =
      ((List.range (R + 1)).map fun a =>
        (words (List.range (R + 1)) k).countP (fun w => (a :: w).sum == s)).sum := by
    simp only [words, List.countP_flatMap]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, List.countP_map]
    rfl
  have h2 : ∀ a, (words (List.range (R + 1)) k).countP (fun w => (a :: w).sum == s) =
      if a ≤ s then (words (List.range (R + 1)) k).countP (fun A => A.sum == s - a) else 0 := by
    intro a
    split_ifs with ha
    · apply List.countP_congr
      intro w _
      simp only [List.sum_cons, beq_iff_eq]
      omega
    · rw [List.countP_eq_zero]
      intro w _
      simp only [List.sum_cons, beq_iff_eq]
      omega
  rw [h1, listSum_range, Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_ite,
    Finset.sum_const_zero, add_zero]
  rw [show (Finset.range (R + 1)).filter (· ≤ s) = Finset.range (s + 1) by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  congr 2
  funext A
  congr 1
  omega

/-- Stars and bars: the words of length `k + 1` over `0, …, R` with letter sum `s ≤ R` number
`C(s + k, k)`. -/
theorem countP_words (R k s : ℕ) (hs : s ≤ R) :
    (words (List.range (R + 1)) (k + 1)).countP (fun A => A.sum == s) = (s + k).choose k := by
  induction k generalizing s with
  | zero =>
    rw [countP_words_succ R 0 s hs]
    simp only [words, List.countP_cons, List.countP_nil, List.sum_nil, beq_iff_eq, zero_add]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  | succ k ih =>
    rw [countP_words_succ R (k + 1) s hs]
    rw [Finset.sum_congr rfl fun t ht => ih t (by rw [Finset.mem_range] at ht; omega)]
    rw [Nat.sum_range_add_choose]
    congr 1

/-- For `n ≥ 1` there are `C(n^2 + r - 1, r)` basis matrices. -/
theorem length_matrices_eq (n r : ℕ) (hn : 1 ≤ n) :
    (SchurAlgebras.matrices n r).length = (r + (n * n - 1)).choose (n * n - 1) := by
  unfold SchurAlgebras.matrices
  rw [← List.countP_eq_length_filter]
  have hnn := Nat.mul_le_mul hn hn
  obtain ⟨k, hk⟩ : ∃ k, n * n = k + 1 := ⟨n * n - 1, by omega⟩
  rw [hk, countP_words r k r le_rfl]
  simp

/-- The number of basis matrices is at most `(n^2 + r - 1)!/(r! (n^2 - 1)!)`. -/
theorem length_matrices_le (n r : ℕ) :
    ((SchurAlgebras.matrices n r).length : ℚ) ≤
      ((Nat.factorial (((n ^ 2) + r) - 1) : ℕ) : ℚ) /
        (((Nat.factorial r : ℕ) : ℚ) * ((Nat.factorial ((n ^ 2) - 1) : ℕ) : ℚ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [SchurAlgebras.matrices, words]
    · have h0 : (SchurAlgebras.matrices 0 r).length = 0 := by
        simp [SchurAlgebras.matrices, words]
        omega
      rw [h0, Nat.cast_zero]
      positivity
  · have hnn := Nat.mul_le_mul hn hn
    rw [length_matrices_eq n r hn, Nat.cast_choose ℚ (by omega)]
    have h1 : r + (n * n - 1) - (n * n - 1) = r := by omega
    have h2 : r + (n * n - 1) = n ^ 2 + r - 1 := by rw [sq]; omega
    rw [h1, h2, sq, mul_comm (((n * n - 1).factorial : ℕ) : ℚ)]

/-- The rank of a bilinear map on a space with a basis of `D` elements is at most `D^2`. -/
theorem rank_sq_le {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    [Module.Finite F M] {D : ℕ} (b : Module.Basis (Fin D) F M)
    (f : M →ₗ[F] M →ₗ[F] M) (v : ℚ) (hv : (D : ℚ) ≤ v) :
    ((bilinearRank f : ℕ) : ℚ) ≤ v ^ 2 := by
  have h1 := bilinearRank_le_finrank_mul_finrank f
  rw [finrank_eq_of_basis b] at h1
  have h2 : ((bilinearRank f : ℕ) : ℚ) ≤ (D : ℚ) * D := by exact_mod_cast h1
  have h0 : (0 : ℚ) ≤ D := by positivity
  nlinarith

theorem main (n r : ℕ) (F : Type) [Field F] :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.zeroSchurMultiplication n r F)) : ℕ) : ℚ) ≤ ((((Nat.factorial (((n ^ 2) + r) - 1) : ℕ) : ℚ) / (((Nat.factorial r : ℕ) : ℚ) * ((Nat.factorial ((n ^ 2) - 1) : ℕ) : ℚ))) ^ 2) := by
  have h := rank_sq_le (ZeroSchurAlgebras.basis n r F) (zeroSchurMultiplication n r F) _
    (length_matrices_le n r)
  have h2 := quadraticComplexity_bilinearPolynomials_le_bilinearRank (zeroSchurMultiplication n r F)
  exact le_trans (by exact_mod_cast h2) h

end ZeroSchurAlgebras.R022880