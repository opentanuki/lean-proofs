import Catalogue.JordanSpinFactors
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field

/-! Multiplication in the Jordan spin factor `J(ℝ^5)` has border rank `7`. In the basis `1, e_1, …, e_5` the structure tensor is `T = 1 ⊗ 1 ⊗ 1 + ∑_i (1 ⊗ e_i ⊗ e_i + e_i ⊗ 1 ⊗ e_i + e_i ⊗ e_i ⊗ 1)`. With `S := ∑_i e_i`, the sum `t ∑_i (1 + t e_i)^{⊗3} - (1 + t^2 S)^{⊗3} + (1 - 5 t + t^3) 1^{⊗3}` of `7` terms equals `t^3 T` plus terms of higher order in `t`, which gives the upper bound. A Koszul flattening of degree `1` of a restriction of the first mode to dimension `3` has a `13 × 13` submatrix with an integer inverse up to scale, which gives `13 ≤ 2 r` for the border rank `r`. -/

namespace JordanSpinFactors.R004770
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

/-- The polynomial with the integer coefficient list `p`, constant term first. -/
noncomputable def lp (F : Type*) [Field F] : List ℤ → F[X]
  | [] => 0
  | c :: p => Polynomial.C (c : F) + X * lp F p

/-- The sum of two coefficient lists. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

/-- The product of two coefficient lists. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addL (q.map (a * ·)) (0 :: mulL p q)

theorem lp_addL (F : Type*) [Field F] : ∀ p q, lp F (addL p q) = lp F p + lp F q
  | [], q => by simp [addL, lp]
  | a :: p, [] => by simp [addL, lp]
  | a :: p, b :: q => by
    simp only [addL, lp, lp_addL F p q, Int.cast_add, map_add]
    ring

theorem lp_map (F : Type*) [Field F] (a : ℤ) : ∀ q, lp F (q.map (a * ·)) = Polynomial.C (a : F) * lp F q
  | [] => by simp [lp]
  | b :: q => by
    simp only [List.map_cons, lp, lp_map F a q, Int.cast_mul, map_mul]
    ring

theorem lp_mulL (F : Type*) [Field F] : ∀ p q, lp F (mulL p q) = lp F p * lp F q
  | [], q => by simp [mulL, lp]
  | a :: p, q => by
    simp only [mulL, lp_addL, lp_map, lp, lp_mulL F p q, Int.cast_zero, map_zero]
    ring

theorem eval_lp (F : Type*) [Field F] : ∀ p, (lp F p).eval 0 = ((p.headD 0 : ℤ) : F)
  | [] => by simp [lp]
  | c :: p => by simp [lp]

theorem lp_shift (F : Type*) [Field F] : ∀ (s : ℕ) (p : List ℤ), (∀ k < s, p.getD k 0 = 0) →
    lp F p = X ^ s * lp F (p.drop s)
  | 0, p, _ => by simp
  | s + 1, [], _ => by simp [lp]
  | s + 1, c :: p, h => by
    have hc : c = 0 := by simpa using h 0 (by omega)
    have hp : ∀ k < s, p.getD k 0 = 0 := fun k hk => by simpa using h (k + 1) (by omega)
    rw [lp, hc, lp_shift F s p hp, List.drop_succ_cons]
    simp only [Int.cast_zero, map_zero, zero_add]
    ring

theorem headD_drop : ∀ (s : ℕ) (p : List ℤ), (p.drop s).headD 0 = p.getD s 0
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, _ :: _ => by simp

/-- The sum of coefficient lists over the terms. -/
def sumL {r : ℕ} (f : Fin r → List ℤ) : List ℤ := (List.ofFn f).foldr addL []

theorem lp_sumL (F : Type*) [Field F] {r : ℕ} (f : Fin r → List ℤ) : lp F (sumL f) = ∑ t, lp F (f t) := by
  simp only [sumL]
  induction r with
  | zero => simp [lp]
  | succ r ih =>
    rw [List.ofFn_succ, List.foldr_cons, lp_addL, ih, Fin.sum_univ_succ]

/-- A polynomial degeneration with integer polynomial data. Let `A t i`, `B t j`, `C t o` be integer
polynomials in `t`, given by their coefficient lists. If `∑ t, A t i * B t j * C t o` has no
coefficients below `t^s` and its coefficient of `t^s` is `T i j o`, then `T` has border rank at most
`r` over every field. -/
theorem borderRank_le_of_laurent {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k ℤ)
    (A : Fin r → Fin m → List ℤ) (B : Fin r → Fin n → List ℤ) (C : Fin r → Fin k → List ℤ) (s : ℕ)
    (hlow : ∀ i j o, ∀ e < s, (sumL fun t => mulL (mulL (A t i) (B t j)) (C t o)).getD e 0 = 0)
    (hs : ∀ i j o, (sumL fun t => mulL (mulL (A t i) (B t j)) (C t o)).getD s 0 = T i j o) :
    borderRank (fun i j o => (T i j o : F)) ≤ r := by
  have hτ := tF_ne_zero F
  let S : Fin m → Fin n → Fin k → List ℤ := fun i j o => sumL fun t => mulL (mulL (A t i) (B t j)) (C t o)
  refine HasPolynomialDegeneration.borderRank_le ⟨fun i j o => lp F ((S i j o).drop s), fun i j o => ?_, ⟨?_⟩⟩
  · rw [eval_lp, headD_drop]
    exact congrArg (fun z : ℤ => (z : F)) (hs i j o)
  · exact
    { a := fun t i => algebraMap F[X] (FractionRing F[X]) (lp F (A t i))
      b := fun t j => algebraMap F[X] (FractionRing F[X]) (lp F (B t j))
      c := fun t o => algebraMap F[X] (FractionRing F[X]) (lp F (C t o)) * (tF F ^ s)⁻¹
      coefficients := fun i j o => by
        have e := lp_shift F s (S i j o) (hlow i j o)
        have e2 : lp F (S i j o) = ∑ t, lp F (A t i) * lp F (B t j) * lp F (C t o) := by
          simp only [S, lp_sumL, lp_mulL]
        rw [e2] at e
        have e3 := congrArg (algebraMap F[X] (FractionRing F[X])) e
        simp only [map_sum, map_mul, map_pow] at e3
        rw [show algebraMap F[X] (FractionRing F[X]) X = tF F from rfl] at e3
        rw [show (∑ t, algebraMap F[X] (FractionRing F[X]) (lp F (A t i)) *
            algebraMap F[X] (FractionRing F[X]) (lp F (B t j)) *
            (algebraMap F[X] (FractionRing F[X]) (lp F (C t o)) * (tF F ^ s)⁻¹)) =
            (∑ t, algebraMap F[X] (FractionRing F[X]) (lp F (A t i)) *
            algebraMap F[X] (FractionRing F[X]) (lp F (B t j)) *
            algebraMap F[X] (FractionRing F[X]) (lp F (C t o))) * (tF F ^ s)⁻¹ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring, e3]
        field_simp }


theorem tensor_cast : Tensor.spinFactor ℝ 5 = fun i j o => ((Tensor.spinFactor ℤ 5 i j o : ℤ) : ℝ) := by
  funext i j o
  exact Tensor.spinFactor_eq_cast ℝ 5 i j o

theorem upper : borderRank (Tensor.spinFactor ℝ 5) ≤ 7 := by
  rw [tensor_cast]
  exact borderRank_le_of_laurent ℝ _
    ![![[1], [0, 1], [], [], [], []], ![[1], [], [0, 1], [], [], []], ![[1], [], [], [0, 1], [], []], ![[1], [], [], [], [0, 1], []], ![[1], [], [], [], [], [0, 1]], ![[1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1]], ![[1], [], [], [], [], []]]
    ![![[1], [0, 1], [], [], [], []], ![[1], [], [0, 1], [], [], []], ![[1], [], [], [0, 1], [], []], ![[1], [], [], [], [0, 1], []], ![[1], [], [], [], [], [0, 1]], ![[1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1]], ![[1], [], [], [], [], []]]
    ![![[0, 1], [0, 0, 1], [], [], [], []], ![[0, 1], [], [0, 0, 1], [], [], []], ![[0, 1], [], [], [0, 0, 1], [], []], ![[0, 1], [], [], [], [0, 0, 1], []], ![[0, 1], [], [], [], [], [0, 0, 1]], ![[-1], [0, 0, -1], [0, 0, -1], [0, 0, -1], [0, 0, -1], [0, 0, -1]], ![[1, -5, 0, 1], [], [], [], [], []]] 3 (by decide +kernel) (by decide +kernel)

theorem lower : 7 ≤ borderRank (Tensor.spinFactor ℝ 5) := by
  have h := le_borderRank_of_int_koszul ℝ (Tensor.spinFactor ℤ 5) ![![0, -1, 0, -1, 1, 1], ![1, 1, 0, -1, 1, -1], ![1, 1, -1, 1, 0, 0]]
    ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2), ((1, 2), 4)]
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0], ![0, 1, 0, -1, 1, 1, 1, -2, 1, 1, -1, 2, -1], ![2, -2, 2, 2, -2, 2, 0, 0, 0, 0, 0, -6, 0], ![0, -1, 0, 1, 1, 1, 1, 0, 1, 1, 1, -2, 1], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0], ![0, 1, 0, 1, -1, -1, -1, 0, -1, -1, -1, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2], ![-2, 3, 0, -1, 1, -3, -1, 0, -1, -1, -1, 6, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0]]
    (2) (by decide +kernel) (by norm_num)
  rw [← tensor_cast] at h
  change 13 ≤ 2 * _ at h
  omega

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.jordanSpinFactorProduct 5 ℝ) = 7 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  exact le_antisymm upper lower

end JordanSpinFactors.R004770