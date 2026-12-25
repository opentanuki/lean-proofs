import OpenTanuki.Additivity.ExplicitPair.Construction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Linear algebra for recovering the mixed slice spaces

This module collects four facts over a field `K` that the recovery of a modified core from a
residual tensor uses.

- Finitely many nonzero vectors of `K^a` over an infinite field are all moved off zero by one
  linear functional `ψ` (`exists_dotProduct_ne_zero`).
- Let `z g c` be vectors of `K^a`, indexed by `g < p` and by columns `c < u`. Suppose that for every
  functional `ψ` some set of at least `n` columns has the same contracted vectors
  `(ψ · z g c)_g`. Then over an infinite field one set of at least `n` columns has the same vectors
  `z g c` themselves (`exists_common_columns`). This is the statement that a vector space over an
  infinite field is not a finite union of proper subspaces, in the form needed here.
- Let `U` be an `n × u` matrix and suppose that `Y = E + Z U` for matrices `E`, `Y` of size `t × u`.
  Then the rank of `E` modulo the row space of `U`, which is `rank [E; U] - n` when `U` has
  independent rows, is at most the rank of `Y` (`rank_fromRows_sub_le`).
- Let `Q` be the `u × n` matrix with entries `Q c d = (c + 1)^d` over a field of characteristic
  zero, and let `J` be a set of at least `n` columns on which the vectors `z g c` agree. Then `Q`
  has a left inverse `R` supported on the columns in `J` (`exists_leftInverse_localQ`), and then
  `∑ c, R β c (W Q_c)_γ = W γ β` for every matrix `W` with `n` columns
  (`sum_mul_mulVec_localQ`).
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

variable {K : Type*} [Field K]

/-- Over an infinite field, one linear functional is nonzero on finitely many nonzero vectors. Let
`D` be a finite set of nonzero vectors of `K^a`. Then some `ψ ∈ K^a` has `ψ · d ≠ 0` for every
`d ∈ D`. The proof takes `ψ = (1, x, x², …)` for an `x` that is not a root of the product of the
polynomials `∑ α, d_α X^α`. -/
theorem exists_dotProduct_ne_zero [Infinite K] {a : ℕ} (D : Finset (Vec a K))
    (hD : ∀ d ∈ D, d ≠ 0) : ∃ ψ : Vec a K, ∀ d ∈ D, ψ ⬝ᵥ d ≠ 0 := by
  classical
  let p : Vec a K → Polynomial K := fun d =>
    ∑ α : Fin a, Polynomial.C (d α) * Polynomial.X ^ (α : ℕ)
  have hp : ∀ d ∈ D, p d ≠ 0 := by
    intro d hd h0
    apply hD d hd
    funext α
    have := congrArg (fun q => Polynomial.coeff q (α : ℕ)) h0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single α] at this
    · simpa using this
    · intro β _ hβ
      have : (α : ℕ) ≠ β := fun h => hβ (Fin.ext h).symm
      simp [this]
    · simp
  have hP : ∏ d ∈ D, p d ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨x, hx⟩ : ∃ x : K, (∏ d ∈ D, p d).eval x ≠ 0 := by
    by_contra h
    exact hP (Polynomial.funext fun x => by simpa using not_not.mp (not_exists.mp h x))
  refine ⟨fun α => x ^ (α : ℕ), fun d hd => ?_⟩
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at hx
  have := hx d hd
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at this
  simpa [dotProduct, mul_comm] using this

/-- One set of columns works for every contraction. Let `K` be an infinite field and let
`z g c ∈ K^a` for `g < p` and `c < u`. Suppose that for every `ψ ∈ K^a` there is a set `J` of at
least `n` columns such that the vectors `(ψ · z g c)_g` coincide for all `c ∈ J`. Then there is a
set `J` of at least `n` columns such that `z g c = z g c'` for all `g` and all `c, c' ∈ J`. -/
theorem exists_common_columns [Infinite K] {a p u n : ℕ} (z : Fin p → Fin u → Vec a K)
    (h : ∀ ψ : Vec a K, ∃ J : Finset (Fin u), n ≤ J.card ∧
      ∀ c ∈ J, ∀ c' ∈ J, (fun g => ψ ⬝ᵥ z g c) = (fun g => ψ ⬝ᵥ z g c')) :
    ∃ J : Finset (Fin u), n ≤ J.card ∧ ∀ g, ∀ c ∈ J, ∀ c' ∈ J, z g c = z g c' := by
  classical
  let D : Finset (Vec a K) :=
    ((Finset.univ : Finset (Fin p × Fin u × Fin u)).image
      fun q => z q.1 q.2.1 - z q.1 q.2.2).filter (· ≠ 0)
  obtain ⟨ψ, hψ⟩ := exists_dotProduct_ne_zero D (fun d hd => (Finset.mem_filter.mp hd).2)
  obtain ⟨J, hJ, hagree⟩ := h ψ
  refine ⟨J, hJ, fun g c hc c' hc' => ?_⟩
  by_contra hne
  have hmem : z g c - z g c' ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(g, c, c'), Finset.mem_univ _, rfl⟩,
      sub_ne_zero.mpr hne⟩
  apply hψ _ hmem
  have := congrFun (hagree c hc c' hc') g
  rw [dotProduct_sub, this, sub_self]

/-- The rank modulo a row space is at most the rank of a perturbation by that row space. Let `U`
be an `n × u` matrix, let `E`, `Y` be `t × u` matrices and `Z` a `t × n` matrix with
`Y = E + Z U`. Then `rank [E; U] - n ≤ rank Y`, where `[E; U]` stacks the rows of `E` above those
of `U`. -/
theorem rank_fromRows_sub_le {t u n : ℕ} (E Y : Matrix (Fin t) (Fin u) K)
    (U : Matrix (Fin n) (Fin u) K) (Z : Matrix (Fin t) (Fin n) K) (h : Y = E + Z * U) :
    (Matrix.fromRows E U).rank - n ≤ Y.rank := by
  have hZU : ∀ i, (Z * U) i ∈ Submodule.span K (Set.range U) := by
    intro i
    have : (Z * U) i = ∑ j, Z i j • U j := by
      funext x
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hle : Submodule.span K (Set.range (Matrix.fromRows E U)) ≤
      Submodule.span K (Set.range Y) ⊔ Submodule.span K (Set.range U) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases i with i | j
    · have hE : Matrix.fromRows E U (Sum.inl i) = Y i - (Z * U) i := by
        rw [h]; funext x; simp [Matrix.fromRows_apply_inl]
      rw [SetLike.mem_coe, hE]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
        (Submodule.mem_sup_right (hZU i))
    · have hU : Matrix.fromRows E U (Sum.inr j) = U j := by
        funext x; simp [Matrix.fromRows_apply_inr]
      rw [SetLike.mem_coe, hU]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K (Set.range Y))
    (Submodule.span K (Set.range U))
  have h3 : Module.finrank K (Submodule.span K (Set.range U)) ≤ n := by
    have := finrank_range_le_card (R := K) U
    simpa [Set.finrank] using this
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  change Module.finrank K (Submodule.span K (Set.range (Matrix.fromRows E U))) - n ≤
    Module.finrank K (Submodule.span K (Set.range Y))
  omega

/-- A left inverse of `Q` supported on agreeing columns. Let `K` be a field of characteristic zero,
let `Q` be the `u × n` matrix with `Q c d = (c + 1)^d`, and let `z g c ∈ K^a` for `g < p` and
`c < u`. Suppose that `J` is a set of at least `n` columns with `z g c = z g c'` for all `g` and
all `c, c' ∈ J`. Then there are an `n × u` matrix `R` with `R Q = 1` and vectors `ζ g ∈ K^a` such
that `R β c • z g c = R β c • ζ g` for all `g`, `c` and `β`: every column `c` on which `R` is
nonzero carries the common vectors `ζ g`. The matrix `R` is `Q_J'⁻¹` on the coordinates of an
`n`-element subset `J' ⊆ J` and zero elsewhere, where `Q_J'` is the Vandermonde matrix formed by
the rows of `Q` in `J'`. -/
theorem exists_leftInverse_localQ [CharZero K] {a p u n : ℕ} (z : Fin p → Fin u → Vec a K)
    (J : Finset (Fin u)) (hJ : n ≤ J.card) (hz : ∀ g, ∀ c ∈ J, ∀ c' ∈ J, z g c = z g c') :
    ∃ (R : Matrix (Fin n) (Fin u) K) (ζ : Fin p → Vec a K),
      R * (localQ u n : Matrix (Fin u) (Fin n) K) = 1 ∧ ∀ g c β, R β c • z g c = R β c • ζ g := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, by ext i; exact i.elim0, fun g c β => β.elim0⟩
  obtain ⟨c₀, hc₀⟩ : J.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hn hJ)
  obtain ⟨J', hJ'J, hJ'⟩ := Finset.exists_subset_card_eq hJ
  let e := J'.orderEmbOfFin hJ'
  let Qe : Matrix (Fin n) (Fin n) K := (localQ u n : Matrix (Fin u) (Fin n) K).submatrix e id
  have hQe : Qe.det ≠ 0 := by
    have : Qe = Matrix.vandermonde fun j => ((e j : ℕ) + 1 : K) := by
      ext i d
      simp [Qe, localQ, Matrix.vandermonde_apply]
    rw [this, Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    have h' : ((e i : ℕ) : K) = ((e j : ℕ) : K) := by simpa using hij
    exact e.injective (Fin.ext (Nat.cast_injective h'))
  let sel : Matrix (Fin n) (Fin u) K := Matrix.of fun j c => if e j = c then 1 else 0
  refine ⟨Qe⁻¹ * sel, fun g => z g c₀, ?_, ?_⟩
  · have hsel : sel * (localQ u n : Matrix (Fin u) (Fin n) K) = Qe := by
      ext j d
      simp [sel, Qe, Matrix.mul_apply]
    rw [Matrix.mul_assoc, hsel, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQe)]
  · intro g c β
    by_cases hc : c ∈ J
    · rw [hz g c hc c₀ hc₀]
    · have h0 : (Qe⁻¹ * sel) β c = 0 := by
        simp only [Matrix.mul_apply, sel, Matrix.of_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : e j ≠ c := fun h => hc (hJ'J (h ▸ Finset.orderEmbOfFin_mem J' hJ' j))
        simp [this]
      rw [h0, zero_smul, zero_smul]

/-- A left inverse of `Q` undoes the right factor `Q` of a matrix. Let `R` be an `n × u` matrix
with `R Q = 1`, where `Q` is the `u × n` matrix with `Q c d = (c + 1)^d`, and let `W` be an
`m × n` matrix. Then `∑ c, R β c (W Q_c)_γ = W γ β`, where `Q_c` is row `c` of `Q`. -/
theorem sum_mul_mulVec_localQ {u n m : ℕ} (R : Matrix (Fin n) (Fin u) K)
    (hR : R * (localQ u n : Matrix (Fin u) (Fin n) K) = 1) (W : Matrix (Fin m) (Fin n) K)
    (β : Fin n) (γ : Fin m) :
    ∑ c, R β c * (W *ᵥ (localQ u n : Matrix (Fin u) (Fin n) K) c) γ = W γ β := by
  have h : ∀ δ, ∑ c, R β c * (localQ u n : Matrix (Fin u) (Fin n) K) c δ =
      (1 : Matrix (Fin n) (Fin n) K) β δ := fun δ => by
    rw [← hR, Matrix.mul_apply]
  calc ∑ c, R β c * (W *ᵥ (localQ u n : Matrix (Fin u) (Fin n) K) c) γ
      = ∑ δ, W γ δ * ∑ c, R β c * (localQ u n : Matrix (Fin u) (Fin n) K) c δ := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = W γ β := by
        simp only [h, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

end OpenTanuki.Additivity.ExplicitPair
