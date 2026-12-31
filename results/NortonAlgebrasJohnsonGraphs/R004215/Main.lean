import Catalogue.NortonAlgebrasJohnsonGraphs
import Catalogue.RankHelpers.NonassociativeBounds
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, the Norton algebra of the Johnson graph `J(5, 2)` has multiplication of tensor rank
at most `10`. The product is `f ⋆ g = π(f ∘ g)` with the coordinatewise product `∘` on the ten edges of the
complete graph on five points and a linear projection `π`, so `f ⋆ g = ∑_e f(e) g(e) π(δ_e)` uses one product
per edge. The structure constants are rational with denominators dividing `6`; they are evaluated over `ℚ`
and mapped to `ℂ`. -/

namespace NortonAlgebrasJohnsonGraphs.R004215
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- Six times the structure constants. -/
def table : Tensor 5 5 5 ℤ := ![![![2, 0, -4, 0, 0], ![0, 0, -2, -2, 2], ![-2, 0, -2, 0, 0], ![-1, -1, -1, -1, 1], ![-1, 1, -3, -1, 1]],
    ![![0, 0, -2, -2, 2], ![0, 2, 0, -4, 0], ![-1, -1, -1, -1, 1], ![0, -2, 0, -2, 0], ![1, -1, -1, -3, 1]],
    ![![-2, 0, -2, 0, 0], ![-1, -1, -1, -1, 1], ![-4, 0, 2, 0, 0], ![-2, -2, 0, 0, 2], ![-3, -1, -1, 1, 1]],
    ![![-1, -1, -1, -1, 1], ![0, -2, 0, -2, 0], ![-2, -2, 0, 0, 2], ![0, -4, 0, 2, 0], ![-1, -3, 1, -1, 1]],
    ![![-1, 1, -3, -1, 1], ![1, -1, -1, -3, 1], ![-3, -1, -1, 1, 1], ![-1, -3, 1, -1, 1], ![-2, -2, -2, -2, 4]]]

set_option maxHeartbeats 4000000 in
theorem tensorQ : ∀ a b c, NortonAlgebrasJohnsonGraphs.tensor 5 ℚ a b c = (table a b c : ℚ) / 6 := by
  decide +kernel

theorem coordAt_map {d : ℕ} (x : Fin d → ℚ) (k : ℕ) :
    ((NortonAlgebrasJohnsonGraphs.coordAt x k : ℚ) : ℂ) =
      NortonAlgebrasJohnsonGraphs.coordAt (fun k => (x k : ℂ)) k := by
  unfold NortonAlgebrasJohnsonGraphs.coordAt
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
theorem extend_map {d : ℕ} (x : Fin d → ℚ) (i j : ℕ) :
    ((NortonAlgebrasJohnsonGraphs.extend 5 x i j : ℚ) : ℂ) =
      NortonAlgebrasJohnsonGraphs.extend 5 (fun k => (x k : ℂ)) i j := by
  simp only [NortonAlgebrasJohnsonGraphs.extend, NortonAlgebrasJohnsonGraphs.edgeValue]
  split_ifs <;> simp only [Rat.cast_sub, Rat.cast_neg, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat,
    apply_ite (fun q : ℚ => (q : ℂ)), Rat.cast_zero, coordAt_map]

set_option maxHeartbeats 4000000 in
theorem proj_map (h : ℕ → ℕ → ℚ) (i j : ℕ) :
    ((NortonAlgebrasJohnsonGraphs.proj 5 h i j : ℚ) : ℂ) =
      NortonAlgebrasJohnsonGraphs.proj 5 (fun a b => (h a b : ℂ)) i j := by
  simp only [NortonAlgebrasJohnsonGraphs.proj, Rat.cast_sub, Rat.cast_sum, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_mul, apply_ite (fun q : ℚ => (q : ℂ)), Rat.cast_zero]

theorem tensor_cast (a b c : Fin (5 * (5 - 3) / 2)) :
    NortonAlgebrasJohnsonGraphs.tensor 5 ℂ a b c = (table a b c : ℂ) / 6 := by
  have h := congrArg (fun q : ℚ => (q : ℂ)) (tensorQ a b c)
  simp only [NortonAlgebrasJohnsonGraphs.tensor, proj_map, Rat.cast_mul, extend_map] at h
  have hs : ∀ e : Fin (5 * (5 - 3) / 2), (fun k : Fin (5 * (5 - 3) / 2) => (((Pi.single e (1 : ℚ) : Fin (5 * (5 - 3) / 2) → ℚ) k : ℚ) : ℂ)) =
      (Pi.single e (1 : ℂ) : Fin (5 * (5 - 3) / 2) → ℂ) := by
    intro e
    funext k
    by_cases hk : k = e
    · subst hk; simp
    · simp [hk]
  simp only [hs] at h
  rw [NortonAlgebrasJohnsonGraphs.tensor, h]
  push_cast
  ring

/-- The edge functionals, the left and right factors. -/
def leftZ : Fin 10 → Fin 5 → ℤ :=
  ![![0, 0, 1, 1, 1],
    ![1, 1, 0, 0, 1],
    ![-1, 0, -1, 0, -1],
    ![0, -1, 0, -1, -1],
    ![-1, -1, -1, -1, -1],
    ![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

/-- Six times the projected edge indicators, the output factors. -/
def outZ : Fin 10 → Fin 5 → ℤ :=
  ![![-1, -1, 1, 1, 1],
    ![1, 1, -1, -1, 1],
    ![-1, 1, -1, 1, -1],
    ![1, -1, 1, -1, -1],
    ![-1, -1, -1, -1, 1],
    ![3, -1, -1, 1, -1],
    ![-1, 3, 1, -1, -1],
    ![-1, 1, 3, -1, -1],
    ![1, -1, -1, 3, -1],
    ![-1, -1, -1, -1, 3]]

theorem decomp : ∀ a b c, table a b c = ∑ t, leftZ t a * leftZ t b * outZ t c := by
  decide +kernel

theorem main [CharZero ℂ] :
    OpenTanuki.bilinearRank (Catalogue.nortonJohnsonProduct 5 ℂ) ≤ 10 := by
  have e : OpenTanuki.bilinearRank (Catalogue.nortonJohnsonProduct 5 ℂ) =
      tensorRank (NortonAlgebrasJohnsonGraphs.tensor 5 ℂ) := algebraRank_structAlg _
  rw [e]
  exact tensorRank_le
    { a := fun t i => (leftZ t i : ℂ)
      b := fun t j => (leftZ t j : ℂ)
      c := fun t o => (outZ t o : ℂ) / 6
      coefficients := fun i j o => by
        rw [tensor_cast, decomp i j o]
        push_cast
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring }

end NortonAlgebrasJohnsonGraphs.R004215