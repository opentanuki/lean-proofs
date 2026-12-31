import Catalogue.TruncatedPositiveWittAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic

/-! The bracket of the truncated positive Witt algebra `V_n`, `[e_i, e_j] = (j - i) e_{i+j}`, has border
rank at most `2n - 2` over `ℂ`. It is the difference of the products `e_i ∘ e_j := j e_{i+j}` and
`e_i ∘' e_j := i e_{i+j}`. With the weight `i` on `e_i`, both live on the face `i + j = k`. For the
`n - 1` nodes `x_l := l + 1`, the products of `∑_i x_l^i e_i*` and `∑_j j x_l^j e_j*` with the vectors
`∑_k c_{k l} e_k / x_l^2`, where `c` inverts the Vandermonde matrix of the nodes in the exponents
`2, …, n`, sum to a tensor that agrees with the first product on and below that face, and similarly
for the second; each gives a degeneration of length `n - 1`, and degenerations add. -/

namespace TruncatedPositiveWittAlgebras.R004603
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
equals `T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face, then `T` has a polynomial
degeneration of length `r`. -/
theorem hpd_of_weightedF {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k F)
    (A : Fin r → Fin m → F) (B : Fin r → Fin n → F) (C : Fin r → Fin k → F)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) :
    HasPolynomialDegeneration T r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k F := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C (M i j o) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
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


theorem hpd_add {m n k r s : ℕ} {F : Type*} [Field F] {T T' : Tensor m n k F}
    (h : HasPolynomialDegeneration T r) (h' : HasPolynomialDegeneration T' s) :
    HasPolynomialDegeneration (T + T') (r + s) := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  obtain ⟨Q', hQ', ⟨d'⟩⟩ := h'
  refine ⟨Q + Q', fun i j o => by simp [hQ, hQ'], ⟨?_⟩⟩
  have e : (fun i j o => algebraMap F[X] (FractionRing F[X]) ((Q + Q') i j o)) =
      (fun i j o => algebraMap F[X] (FractionRing F[X]) (Q i j o)) +
        (fun i j o => algebraMap F[X] (FractionRing F[X]) (Q' i j o)) := by
    funext i j o
    simp
  rw [e]
  exact d.append d'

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

/-- The product `e_i ∘ e_j := α(i) β(j) e_{i+j}` for `i + j ≤ n`, with `e_i` at index `i - 1`. -/
def Tab (n : ℕ) (α β : ℕ → ℂ) : Tensor n n n ℂ := fun a b c =>
  if (c : ℕ) + 1 = (a : ℕ) + 1 + ((b : ℕ) + 1) then α a * β b else 0

theorem tab_hpd (n : ℕ) (α β : ℕ → ℂ) : HasPolynomialDegeneration (Tab n α β) (n - 1) := by
  obtain ⟨Cv, hCv⟩ := vand_inv (n - 1)
  have key : ∀ (a b : ℕ) (e' : Fin (n - 1)) (hab : a + b < n - 1),
      ∑ l, α a * x l ^ (a + 1) * (β b * x l ^ (b + 1)) * (Cv e' l / x l ^ 2) =
        α a * β b * (if e' = ⟨a + b, hab⟩ then 1 else 0) := by
    intro a b e' hab
    rw [← hCv e' ⟨a + b, hab⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hx := x_ne_zero l
    field_simp
    ring
  refine hpd_of_weightedF ℂ _
    (fun l a => α a * x l ^ ((a : ℕ) + 1)) (fun l b => β b * x l ^ ((b : ℕ) + 1))
    (fun l c => if h : 1 ≤ (c : ℕ) then Cv ⟨(c : ℕ) - 1, by have := c.isLt; omega⟩ l / x l ^ 2 else 0)
    (fun a => (a : ℕ) + 1) (fun b => (b : ℕ) + 1) (fun c => (c : ℕ) + 1) ?_ ?_ ?_
  · intro a b c h
    have hc : 1 ≤ (c : ℕ) := by omega
    have hab : (a : ℕ) + b < n - 1 := by have := c.isLt; omega
    simp only [hc, ↓reduceDIte]
    rw [key (a : ℕ) (b : ℕ) _ hab, ite_eq_right_of_eq_false _ _ (eq_false (by
      intro h'; simp only [Fin.ext_iff] at h'; omega)), mul_zero]
  · intro a b c h
    have hc : 1 ≤ (c : ℕ) := by omega
    have hab : (a : ℕ) + b < n - 1 := by have := c.isLt; omega
    simp only [hc, ↓reduceDIte]
    rw [key (a : ℕ) (b : ℕ) _ hab, ite_eq_left_of_eq_true _ _ (eq_true (by
      simp only [Fin.ext_iff]; omega)), mul_one]
    simp only [Tab]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · intro a b c h
    simp only [Tab]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem upper (n : ℕ) : borderRank (TruncatedPositiveWittAlgebras.tensor n ℂ) ≤ 2 * n - 2 := by
  have h := hpd_add (tab_hpd n (fun _ => 1) (fun b => ((b + 1 : ℕ) : ℂ)))
    (tab_hpd n (fun a => -((a + 1 : ℕ) : ℂ)) (fun _ => 1))
  have e : Tab n (fun _ => 1) (fun b => ((b + 1 : ℕ) : ℂ)) + Tab n (fun a => -((a + 1 : ℕ) : ℂ)) (fun _ => 1) =
      TruncatedPositiveWittAlgebras.tensor n ℂ := by
    funext a b c
    simp only [Tab, TruncatedPositiveWittAlgebras.tensor, Pi.add_apply]
    split_ifs <;> push_cast <;> ring
  rw [e] at h
  exact h.borderRank_le.trans (by omega)

theorem main (n : ℕ) (h_n : 6 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.truncatedPositiveWittBracket n ℂ) ≤ (2 * n - 2) := by
  have _ := h_n
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  exact upper n

end TruncatedPositiveWittAlgebras.R004603