import Catalogue.NortonAlgebrasBilinearFormsGraphs
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the Norton algebras `N(H_q(d, e), V_i)` against the records O000226,
M000476, M000714, and M000715 over `ℚ`, for `(d, e, i, q) = (1, 2, 1, 3)` over `ZMod 3`,
`(1, 3, 1, 2)` over `ZMod 2`, and `(2, 2, 1, 2)` over `ZMod 2`, each field listed by its values
`0, 1, …`. Matrix ranks are not computed by evaluation, so the checks first prove that a row has
rank `1` exactly when it is nonzero and that a `2 × 2` matrix has rank `1` exactly when it is
nonzero with zero determinant. The expected values were computed outside Lean by listing the
matrices of rank `i` in lexicographic order, with ranks found by elimination, and applying Huang's
rule `ψ_B ⋆ ψ_C = ψ_{B+C}` if `rank(B + C) = i` and `0` otherwise: the lists of matrices, the
multiplication tables (for `(2, 2, 1, 2)` with `36` products that vanish because `B + C` has rank
`2`), and, for `(1, 2, 1, 3)`, the product `ψ_{(0,1)} ⋆ ψ_{(1,0)} = ψ_{(1,1)}`, the square
`ψ_{(0,1)}^2 = ψ_{(0,2)}`, and the associator
`(ψ_{(0,1)}, ψ_{(0,2)}, ψ_{(1,0)}) = -ψ_{(1,0)}`, where `ψ_{(0,1)} ⋆ ψ_{(0,2)} = 0` because
`(0,1) + (0,2) = 0`. -/

namespace Catalogue.Tests.NortonAlgebrasBilinearFormsGraphs

open Catalogue OpenTanuki MvPolynomial Module NortonAlgebrasBilinearFormsGraphs

/-- `3` is prime, so that `ZMod 3` is a field. -/
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The listing `0, 1, 2` of `ZMod 3`. -/
def σ3 : Fin 3 ≃ ZMod 3 := Equiv.refl _

/-- The listing `0, 1` of `ZMod 2`. -/
def σ2 : Fin 2 ≃ ZMod 2 := Equiv.refl _

private theorem rank_eq_zero_iff' {K : Type*} [Field K] {d e : ℕ} (B : Matrix (Fin d) (Fin e) K) :
    B.rank = 0 ↔ B = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    ext i j
    have := congrFun (congrArg (fun f => f (Pi.single j 1)) h) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this
  · rintro rfl
    ext v
    simp

/-- A row has rank `1` exactly when it is nonzero. -/
private theorem rank_row_eq_one_iff {K : Type*} [Field K] {e : ℕ} (B : Matrix (Fin 1) (Fin e) K) :
    B.rank = 1 ↔ B ≠ 0 := by
  have h := B.rank_le_card_height
  simp only [Fintype.card_fin] at h
  rw [Ne, ← rank_eq_zero_iff']
  omega

private theorem rankMatrices_three : rankMatrices 1 2 1 3 σ3 =
    ([ofList 1 2 [0, 1], ofList 1 2 [0, 2], ofList 1 2 [1, 0], ofList 1 2 [1, 1], ofList 1 2 [1, 2], ofList 1 2 [2, 0], ofList 1 2 [2, 1], ofList 1 2 [2, 2]] : List (Matrix (Fin 1) (Fin 2) (ZMod 3))) := by
  have h : ∀ B : Matrix (Fin 1) (Fin 2) (ZMod 3), decide (B.rank = 1) = decide (B ≠ 0) := fun B => by
    simp only [rank_row_eq_one_iff]
  rw [rankMatrices, List.filter_congr fun B _ => h B]
  decide

private theorem rankMatrices_two : rankMatrices 1 3 1 2 σ2 =
    ([ofList 1 3 [0, 0, 1], ofList 1 3 [0, 1, 0], ofList 1 3 [0, 1, 1], ofList 1 3 [1, 0, 0], ofList 1 3 [1, 0, 1], ofList 1 3 [1, 1, 0], ofList 1 3 [1, 1, 1]] : List (Matrix (Fin 1) (Fin 3) (ZMod 2))) := by
  have h : ∀ B : Matrix (Fin 1) (Fin 3) (ZMod 2), decide (B.rank = 1) = decide (B ≠ 0) := fun B => by
    simp only [rank_row_eq_one_iff]
  rw [rankMatrices, List.filter_congr fun B _ => h B]
  decide

private theorem dim_three : dim 1 2 1 3 σ3 = 8 := by
  rw [dim, rankMatrices_three]
  rfl

private theorem dim_two : dim 1 3 1 2 σ2 = 7 := by
  rw [dim, rankMatrices_two]
  rfl

example : (List.finRange 8).map (fun a => (List.finRange 8).map (fun b => (List.finRange 8).map
    (fun c => tensor 1 2 1 3 (ZMod 3) σ3 ℚ (Fin.cast dim_three.symm a) (Fin.cast dim_three.symm b)
      (Fin.cast dim_three.symm c)))) =
    ([[[0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]],
      [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]]] : List (List (List ℚ))) := by
  simp only [tensor, matrix, rank_row_eq_one_iff, rankMatrices_three]
  decide +kernel

example : (List.finRange 7).map (fun a => (List.finRange 7).map (fun b => (List.finRange 7).map
    (fun c => tensor 1 3 1 2 (ZMod 2) σ2 ℚ (Fin.cast dim_two.symm a) (Fin.cast dim_two.symm b)
      (Fin.cast dim_two.symm c)))) =
    ([[[0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0]],
      [[0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0]],
      [[0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0]],
      [[0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]],
      [[0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]]] : List (List (List ℚ))) := by
  simp only [tensor, matrix, rank_row_eq_one_iff, rankMatrices_two]
  decide +kernel

/-! The case `d = e = 2`, `i = 1`, `q = 2`, where `rank(B + C)` can be `0`, `1`, or `2`: the nine
`2 × 2` matrices of rank `1` over `ZMod 2` and the multiplication table, in which `ψ_B ⋆ ψ_C = 0`
both when `B + C = 0` and when `B + C` has rank `2`. A `2 × 2` matrix has rank `1` exactly when it
is nonzero and its determinant vanishes. -/

/-- A `2 × 2` matrix has rank `2` exactly when its determinant is nonzero. -/
private theorem rank_two_iff {K : Type*} [Field K] (B : Matrix (Fin 2) (Fin 2) K) :
    B.rank = 2 ↔ B.det ≠ 0 := by
  constructor
  · intro h hdet
    obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hk : 1 ≤ Module.finrank K (LinearMap.ker B.mulVecLin) := by
      rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro hbot
      have : v ∈ LinearMap.ker B.mulVecLin := by simpa [Matrix.mulVecLin_apply] using hBv
      rw [hbot] at this
      exact hv ((Submodule.mem_bot K).mp this)
    have := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fin_fun] at this
    rw [Matrix.rank] at h
    omega
  · intro h
    have := Matrix.rank_of_isUnit B ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr h))
    simpa using this

/-- A `2 × 2` matrix has rank `1` exactly when it is nonzero and its determinant vanishes. -/
private theorem rank_two_eq_one_iff {K : Type*} [Field K] (B : Matrix (Fin 2) (Fin 2) K) :
    B.rank = 1 ↔ B ≠ 0 ∧ B.det = 0 := by
  have h := B.rank_le_card_width
  simp only [Fintype.card_fin] at h
  have h0 := rank_eq_zero_iff' B
  have h2 := rank_two_iff B
  constructor
  · intro h1
    refine ⟨fun hB => by rw [← h0] at hB; omega, ?_⟩
    by_contra hd
    have := h2.mpr hd
    omega
  · rintro ⟨hB, hd⟩
    have : B.rank ≠ 0 := fun h' => hB (h0.mp h')
    have : B.rank ≠ 2 := fun h' => h2.mp h' hd
    omega

private theorem rankMatrices_square : rankMatrices 2 2 1 2 σ2 =
    ([ofList 2 2 [0, 0, 0, 1], ofList 2 2 [0, 0, 1, 0], ofList 2 2 [0, 0, 1, 1], ofList 2 2 [0, 1, 0, 0], ofList 2 2 [0, 1, 0, 1], ofList 2 2 [1, 0, 0, 0], ofList 2 2 [1, 0, 1, 0], ofList 2 2 [1, 1, 0, 0], ofList 2 2 [1, 1, 1, 1]] : List (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  have h : ∀ B : Matrix (Fin 2) (Fin 2) (ZMod 2), decide (B.rank = 1) = decide (B ≠ 0 ∧ B.det = 0) :=
    fun B => by simp only [rank_two_eq_one_iff]
  rw [rankMatrices, List.filter_congr fun B _ => h B]
  decide +kernel

private theorem dim_square : dim 2 2 1 2 σ2 = 9 := by
  rw [dim, rankMatrices_square]
  rfl

example : (List.finRange 9).map (fun a => (List.finRange 9).map (fun b => (List.finRange 9).map
    (fun c => tensor 2 2 1 2 (ZMod 2) σ2 ℚ (Fin.cast dim_square.symm a) (Fin.cast dim_square.symm b)
      (Fin.cast dim_square.symm c)))) =
    ([[[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0]],
      [[0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]]] : List (List (List ℚ))) := by
  simp only [tensor, matrix, rank_two_eq_one_iff, rankMatrices_square]
  decide +kernel

/-! The maps on characters for `(d, e, q) = (1, 2, 3)`. -/

/-- The character with index `a`. -/
private noncomputable abbrev ψ (a : Fin 8) : NortonAlgebrasBilinearFormsGraphs 1 2 1 3 (ZMod 3) σ3 ℚ :=
  NortonAlgebrasBilinearFormsGraphs.basis 1 2 1 3 (ZMod 3) σ3 ℚ (Fin.cast dim_three.symm a)

/-- The coordinates of a product of two characters are the structure constants. -/
private theorem ψ_mul_ψ (a b c : Fin 8) : (ψ a * ψ b) (Fin.cast dim_three.symm c) =
    tensor 1 2 1 3 (ZMod 3) σ3 ℚ (Fin.cast dim_three.symm a) (Fin.cast dim_three.symm b)
      (Fin.cast dim_three.symm c) :=
  StructAlg.basis_mul_basis_apply _ _ _

/-- The coordinates of a character. -/
private theorem ψ_apply (a c : Fin 8) : ψ a (Fin.cast dim_three.symm c) = if a = c then 1 else 0 := by
  rw [ψ, NortonAlgebrasBilinearFormsGraphs.basis, StructAlg.basis_apply]
  simp only [Fin.ext_iff, Fin.val_cast]

/-- An element of the algebra is determined by its coordinates at the indices `Fin.cast c`. -/
private theorem ext_cast {x y : NortonAlgebrasBilinearFormsGraphs 1 2 1 3 (ZMod 3) σ3 ℚ}
    (h : ∀ c : Fin 8, x (Fin.cast dim_three.symm c) = y (Fin.cast dim_three.symm c)) : x = y :=
  StructAlg.ext fun k => by simpa using h (Fin.cast dim_three k)

example : nortonBilinearFormsProduct 1 2 1 3 (ZMod 3) σ3 ℚ (ψ 0) (ψ 2) = ψ 3 := by
  refine ext_cast fun c => ?_
  rw [nortonBilinearFormsProduct, LinearMap.mul_apply', ψ_mul_ψ, ψ_apply]
  simp only [tensor, matrix, rank_row_eq_one_iff, rankMatrices_three]
  revert c
  decide +kernel

example (c : Fin 8) : eval (ψ 0) (nortonBilinearFormsSquaring 1 2 1 3 (ZMod 3) σ3 ℚ
    (Fin.cast dim_three.symm c)) = ψ 1 (Fin.cast dim_three.symm c) := by
  rw [nortonBilinearFormsSquaring, NortonAlgebrasBilinearFormsGraphs.basis,
    StructAlg.eval_diagonalPolynomial_mul, ψ_mul_ψ, ψ_apply]
  simp only [tensor, matrix, rank_row_eq_one_iff, rankMatrices_three]
  revert c
  decide +kernel

example : nortonBilinearFormsAssociator 1 2 1 3 (ZMod 3) σ3 ℚ (ψ 0) (ψ 1) (ψ 2) = -ψ 2 := by
  have h1 : ψ 0 * ψ 1 = 0 := ext_cast fun k => by
    rw [ψ_mul_ψ]
    simp only [tensor, matrix, rank_row_eq_one_iff, rankMatrices_three, StructAlg.zero_apply]
    revert k
    decide +kernel
  have h2 : ψ 1 * ψ 2 = ψ 4 := ext_cast fun k => by
    rw [ψ_mul_ψ, ψ_apply]
    simp only [tensor, matrix, rank_row_eq_one_iff, rankMatrices_three]
    revert k
    decide +kernel
  rw [nortonBilinearFormsAssociator, associatorMap_apply, h1, h2, zero_mul, zero_sub]
  refine ext_cast fun k => ?_
  rw [StructAlg.neg_apply, StructAlg.neg_apply, ψ_mul_ψ, ψ_apply]
  simp only [tensor, matrix, rank_row_eq_one_iff, rankMatrices_three]
  revert k
  decide +kernel

end Catalogue.Tests.NortonAlgebrasBilinearFormsGraphs
