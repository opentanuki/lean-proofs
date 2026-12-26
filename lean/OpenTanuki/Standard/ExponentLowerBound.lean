import OpenTanuki.Standard.Strassen
import OpenTanuki.Tensor.Flattening

/-! The trivial lower bound `ω ≥ 2` on the exponent of matrix multiplication. When `p` is
positive, the first flattening of `⟨m, n, p⟩` contains an identity submatrix of size `m n`, so
the rank of `⟨m, n, p⟩` is at least `m n`. In particular the rank of `⟨n, n, n⟩` is at least
`n ^ 2`, and a bound `C n ^ τ` on these ranks for every `n ≥ 1` forces `τ ≥ 2`. Strassen's
algorithm shows that such bounds exist, so their infimum `ω` is at least `2` over every field. -/

namespace OpenTanuki

open Filter

variable {F : Type*} [Field F]

namespace Tensor

/-- Let `F` be a field, and let `m`, `n` and `p` be natural numbers with `p ≥ 1`. Then the rank
of `⟨m, n, p⟩` over `F` is at least `m n`. -/
theorem mul_le_tensorRank_matMul {m n p : ℕ} (hp : 0 < p) :
    m * n ≤ tensorRank (matMul (R := F) m n p) := by
  let c : Fin p := ⟨0, hp⟩
  let g : Fin (m * n) → Fin (n * p) × Fin (m * p) := fun x =>
    (finProdFinEquiv ((finProdFinEquiv.symm x).2, c),
      finProdFinEquiv ((finProdFinEquiv.symm x).1, c))
  have h : (matMul (R := F) m n p).flatFirst.submatrix id g * 1 = 1 := by
    rw [Matrix.mul_one]
    funext x x'
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective x'
    simp only [g, flatFirst, Matrix.submatrix_apply, id, Equiv.symm_apply_apply, matMul_apply,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  simpa using (le_rank_of_mul_submatrix_eq_one _ id g 1 h).trans (rank_flatFirst_le _)

/-- Let `F` be a field, and let `n ≥ 1`. Then the rank of `⟨n, n, n⟩` over `F` is at least
`n ^ 2`. -/
theorem sq_le_tensorRank_matMul {n : ℕ} (hn : 0 < n) :
    n ^ 2 ≤ tensorRank (matMul (R := F) n n n) := by
  simpa [sq] using mul_le_tensorRank_matMul (F := F) (m := n) (n := n) hn

end Tensor

/-- Let `F` be a field, and let `τ` be a real number such that the rank of `⟨n, n, n⟩` over `F`
is at most `C n ^ τ` for some constant `C` and every `n ≥ 1`. Then `τ ≥ 2`. -/
theorem MatMulExponentBound.two_le {τ : ℝ} (h : MatMulExponentBound F τ) : 2 ≤ τ := by
  by_contra! hlt
  obtain ⟨C, hC⟩ := h
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - τ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hnC, hn⟩ := ((hlim.eventually_gt_atTop C).and (eventually_ge_atTop 1)).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (n : ℝ) ^ (2 : ℝ) ≤ C * (n : ℝ) ^ τ := by
    calc (n : ℝ) ^ (2 : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by push_cast; exact Real.rpow_two _
      _ ≤ (tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) : ℝ) := by
        exact_mod_cast Tensor.sq_le_tensorRank_matMul (F := F) hn
      _ ≤ C * (n : ℝ) ^ τ := hC n hn
  have hsplit : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 - τ) * (n : ℝ) ^ τ := by
    rw [← Real.rpow_add hpos, sub_add_cancel]
  have hτ : 0 < (n : ℝ) ^ τ := Real.rpow_pos_of_pos hpos τ
  rw [hsplit] at hsq
  nlinarith

/-- Let `F` be a field. Then the exponent of matrix multiplication over `F` is at least `2`. -/
theorem two_le_matMulExponent (F : Type*) [Field F] : 2 ≤ matMulExponent F :=
  le_csInf ⟨_, matMulExponentBound_strassen F⟩ fun _ h => h.two_le

end OpenTanuki
