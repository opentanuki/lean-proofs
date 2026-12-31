import Catalogue.NullFiliformZinbielAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the null-filiform Zinbiel algebra `Z^d_1`, `e_i e_j = binom(i + j - 1, j) e_{i+j}`,
has border rank `d - 1` over `ℂ`. With the weight `i` on `e_i`, the structure tensor lives on the face
`i + j = k`. For the `d - 1` nodes `x_l := l + 1`, the products of `∑_i x_l^i e_i*/(i-1)!` and
`∑_j x_l^j e_j*/j!` with the vectors `∑_k (k-1)! c_{k l} e_k`, where `c` inverts the Vandermonde matrix
of the nodes in the exponents `2, …, d`, sum to a tensor that agrees with the structure tensor on and
below that face, which gives the upper bound. The products `e_1 e_j = e_{j+1}` give an identity
submatrix of size `d - 1` in the third flattening. -/

namespace NullFiliformZinbielAlgebras.R004534
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` have rank at most `r`, and let
`w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where `w₁ i + w₂ j < w₃ o` and
equals `T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face, then `T` has border rank at
most `r`. -/
theorem borderRank_le_of_weightedF {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k F)
    (A : Fin r → Fin m → F) (B : Fin r → Fin n → F) (C : Fin r → Fin k → F)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) :
    borderRank T ≤ r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k F := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C (M i j o) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega)]
      · rw [h', Nat.sub_self, pow_zero, mul_one]
        exact heq i j o h'.symm
    · rw [eval_zero, hT i j o (by omega)]
  · exact
    { a := fun t i => algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i
      b := fun t j => algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j
      c := fun t o => algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i *
            (algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j) *
            (algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹) =
            algebraMap F (FractionRing F[X]) (M i j o) *
              (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }

/-- The nodes `x_l := l + 1`. -/
noncomputable def x {N : ℕ} (l : Fin N) : ℂ := ((l : ℕ) : ℂ) + 1

theorem x_ne_zero {N : ℕ} (l : Fin N) : x l ≠ 0 := Nat.cast_add_one_ne_zero _

theorem vand_inv (N : ℕ) : ∃ Cv : Matrix (Fin N) (Fin N) ℂ,
    ∀ e' e : Fin N, ∑ l, Cv e' l * x l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hv : Function.Injective (fun l : Fin N => x l) := by
    intro a b h
    simp only [x, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  have hdet : IsUnit (Matrix.vandermonde (fun l : Fin N => x l)).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde (fun l : Fin N => x l))⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h

theorem zsum {N : ℕ} (Cv : Matrix (Fin N) (Fin N) ℂ)
    (hCv : ∀ e' e : Fin N, ∑ l, Cv e' l * x l ^ (e : ℕ) = if e' = e then 1 else 0)
    (a b : ℕ) (K : ℂ) (e' : Fin N) (hab : a + b < N) :
    ∑ l, x l ^ (a + 1) / (a.factorial : ℂ) * (x l ^ (b + 1) / ((b + 1).factorial : ℂ)) *
        (K * Cv e' l / x l ^ 2) =
      K / ((a.factorial : ℂ) * ((b + 1).factorial : ℂ)) * (if e' = ⟨a + b, hab⟩ then 1 else 0) := by
  rw [← hCv e' ⟨a + b, hab⟩, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hx := x_ne_zero l
  have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : ((b + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (b + 1)
  field_simp
  ring

theorem choose_eq (a b : ℕ) :
    (((a + b + 1).factorial : ℂ) / ((a.factorial : ℂ) * ((b + 1).factorial : ℂ))) =
      ((a + b + 1).choose (b + 1) : ℂ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show b + 1 ≤ a + b + 1 by omega)
  rw [show a + b + 1 - (b + 1) = a by omega] at h
  have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : ((b + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (b + 1)
  rw [div_eq_iff (mul_ne_zero ha hb), ← h]
  push_cast
  ring

theorem upper (d : ℕ) : borderRank (NullFiliformZinbielAlgebras.tensor d ℂ) ≤ d - 1 := by
  obtain ⟨Cv, hCv⟩ := vand_inv (d - 1)
  refine borderRank_le_of_weightedF ℂ _
    (fun l a => x l ^ ((a : ℕ) + 1) / ((a : ℕ).factorial : ℂ))
    (fun l b => x l ^ ((b : ℕ) + 1) / (((b : ℕ) + 1).factorial : ℂ))
    (fun l c => if h : 1 ≤ (c : ℕ) then
      (((c : ℕ).factorial : ℂ) * Cv ⟨(c : ℕ) - 1, by have := c.isLt; omega⟩ l / x l ^ 2) else 0)
    (fun a => (a : ℕ) + 1) (fun b => (b : ℕ) + 1) (fun c => (c : ℕ) + 1) ?_ ?_ ?_
  · intro a b c h
    have hc : 1 ≤ (c : ℕ) := by omega
    have hab : (a : ℕ) + b < d - 1 := by have := c.isLt; omega
    simp only [hc, ↓reduceDIte]
    rw [zsum Cv hCv _ _ _ _ hab]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h'; simp only [Fin.ext_iff] at h'; omega)), mul_zero]
  · intro a b c h
    have hc : 1 ≤ (c : ℕ) := by omega
    have hab : (a : ℕ) + b < d - 1 := by have := c.isLt; omega
    simp only [hc, ↓reduceDIte]
    rw [zsum Cv hCv _ _ _ _ hab, ite_eq_left_of_eq_true _ _ (eq_true (by simp only [Fin.ext_iff]; omega)), mul_one,
      show (c : ℕ) = a + b + 1 by omega, choose_eq]
    simp only [NullFiliformZinbielAlgebras.tensor]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    congr 2
    omega
  · intro a b c h
    simp only [NullFiliformZinbielAlgebras.tensor]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem lower (d : ℕ) (h_d : 2 ≤ d) :
    d - 1 ≤ borderRank (NullFiliformZinbielAlgebras.tensor d ℂ) := by
  let S : Matrix (Fin (d - 1)) (Fin d) ℂ := fun o c => if (c : ℕ) = o + 1 then 1 else 0
  have hS : ∀ a b (o : Fin (d - 1)), Tensor.mapThird S (NullFiliformZinbielAlgebras.tensor d ℂ) a b o =
      NullFiliformZinbielAlgebras.tensor d ℂ a b ⟨o + 1, by omega⟩ := by
    intro a b o
    simp only [Tensor.mapThird, S]
    rw [Finset.sum_eq_single ⟨o + 1, by omega⟩]
    · simp
    · intro c _ hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h; exact hc (Fin.ext h))), zero_mul]
    · simp
  have hsel := le_borderRank_of_selection_third
    (Tensor.mapThird S (NullFiliformZinbielAlgebras.tensor d ℂ))
    (fun o => (⟨0, by omega⟩, ⟨o, by omega⟩)) (fun o o' => by
      rw [hS]
      simp only [NullFiliformZinbielAlgebras.tensor, Fin.ext_iff]
      split_ifs with h1 h2 h2
      · simp
      · omega
      · omega
      · rfl)
  exact hsel.trans (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapThird _))

theorem main (d : ℕ) (h_d : 2 ≤ d) :
    OpenTanuki.bilinearBorderRank (Catalogue.nullFiliformZinbielMultiplication d ℂ) = (d - 1) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  exact le_antisymm (upper d) (lower d h_d)

end NullFiliformZinbielAlgebras.R004534