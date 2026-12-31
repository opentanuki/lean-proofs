import Catalogue.FiliformLieAlgebrasM2
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! The bracket of the filiform Lie algebra `𝔪_2(n)` has border rank at most `2n - 4` over `ℂ`. It is
the sum of the brackets `[e_1, e_i] = e_{i+1}` and `[e_2, e_j] = e_{j+2}`, extended by antisymmetry.
For a center `e_p`, the products `(e_p - e_b) ⊗ (e_p + e_b) ⊗ e_{b+s}` over the admissible `b`,
together with `e_p ⊗ e_p ⊗ (-∑ e_c)`, give, with the weight `0` on `e_p` and `1` elsewhere, a
degeneration with one more term than the number of brackets: `n - 1` for the first family and `n - 3`
for the second, and degenerations add. -/

namespace FiliformLieAlgebrasM2.R004398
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

/-- The brackets `[e_p, e_b] = e_{b+s}` for `b > p`, extended by antisymmetry, with `e_i` at index `i`. -/
def Tfam (n p s : ℕ) : Tensor n n n ℂ := fun a b c =>
  (if (a : ℕ) = p ∧ p + 1 ≤ (b : ℕ) ∧ (c : ℕ) = b + s then 1 else 0) -
    (if (b : ℕ) = p ∧ p + 1 ≤ (a : ℕ) ∧ (c : ℕ) = a + s then 1 else 0)

/-- First factors: `e_p - e_{p+1+l}` for `l < N`, and `e_p` for the last term. -/
def fA (p N : ℕ) {n : ℕ} (l : Fin (N + 1)) (a : Fin n) : ℂ :=
  if (l : ℕ) < N then (if (a : ℕ) = p then 1 else 0) - (if (a : ℕ) = p + 1 + l then 1 else 0)
  else (if (a : ℕ) = p then 1 else 0)

/-- Second factors: `e_p + e_{p+1+l}` for `l < N`, and `e_p` for the last term. -/
def fB (p N : ℕ) {n : ℕ} (l : Fin (N + 1)) (b : Fin n) : ℂ :=
  if (l : ℕ) < N then (if (b : ℕ) = p then 1 else 0) + (if (b : ℕ) = p + 1 + l then 1 else 0)
  else (if (b : ℕ) = p then 1 else 0)

/-- Third factors: `e_{p+1+s+l}` for `l < N`, and `-∑_{c ≥ p+1+s} e_c` for the last term. -/
def fC (p s N : ℕ) {n : ℕ} (l : Fin (N + 1)) (c : Fin n) : ℂ :=
  if (l : ℕ) < N then (if (c : ℕ) = p + 1 + s + l then 1 else 0)
  else -(if p + 1 + s ≤ (c : ℕ) then 1 else 0)

theorem msum (n p s N : ℕ) (hN : N = n - (p + 1 + s)) (a b c : Fin n) :
    ∑ l, fA p N l a * fB p N l b * fC p s N l c =
      if p + 1 + s ≤ (c : ℕ) then
        ((if (a : ℕ) = p then 1 else 0) - (if (a : ℕ) = c - s then 1 else 0)) *
          ((if (b : ℕ) = p then 1 else 0) + (if (b : ℕ) = c - s then 1 else 0)) -
        (if (a : ℕ) = p then 1 else 0) * (if (b : ℕ) = p then 1 else 0)
      else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : fA p N (Fin.last N) a * fB p N (Fin.last N) b * fC p s N (Fin.last N) c =
      -((if (a : ℕ) = p then 1 else 0) * (if (b : ℕ) = p then 1 else 0) *
        (if p + 1 + s ≤ (c : ℕ) then 1 else 0)) := by
    simp only [fA, fB, fC, Fin.val_last, lt_irrefl, ↓reduceIte]
    ring
  rw [hlast]
  by_cases hc : p + 1 + s ≤ (c : ℕ)
  · simp only [hc, ↓reduceIte, mul_one]
    have hl : (c : ℕ) - (p + 1 + s) < N := by have := c.isLt; omega
    rw [Finset.sum_eq_single ⟨(c : ℕ) - (p + 1 + s), hl⟩]
    · have e : p + 1 + ((c : ℕ) - (p + 1 + s)) = (c : ℕ) - s := by omega
      have e2 : p + 1 + s + ((c : ℕ) - (p + 1 + s)) = (c : ℕ) := by omega
      simp only [fA, fB, fC, Fin.val_castSucc, hl, ↓reduceIte, e, e2]
      ring
    · intro l _ hl'
      simp only [fC, Fin.val_castSucc, l.isLt, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by
        intro h; exact hl' (Fin.ext (by simp only; omega)))), mul_zero]
    · simp
  · simp only [hc, ↓reduceIte, mul_zero, neg_zero, add_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [fC, Fin.val_castSucc, l.isLt, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]

theorem tfam_hpd (n p s N : ℕ) (hN : N = n - (p + 1 + s)) :
    HasPolynomialDegeneration (Tfam n p s) (N + 1) := by
  refine hpd_of_weightedF ℂ _ (fA p N) (fB p N) (fC p s N)
    (fun a => if (a : ℕ) = p then 0 else 1) (fun b => if (b : ℕ) = p then 0 else 1) (fun _ => 1) ?_ ?_ ?_
  · intro a b c h
    have ha : (a : ℕ) = p := by by_contra h'; simp [h'] at h
    have hb : (b : ℕ) = p := by by_contra h'; simp [h'] at h
    rw [msum n p s N hN]
    split_ifs <;> first | (exfalso; omega) | ring
  · intro a b c h
    rw [msum n p s N hN]
    simp only [Tfam]
    split_ifs at h ⊢ <;> first | (exfalso; omega) | ring
  · intro a b c h
    simp only [Tfam]
    split_ifs at h ⊢ <;> first | (exfalso; omega) | ring

theorem tensor_eq (n : ℕ) : FiliformLieAlgebrasM2.tensor n ℂ = Tfam n 0 1 + Tfam n 1 2 := by
  funext a b c
  have := a.isLt
  have := b.isLt
  have := c.isLt
  simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed, Tfam, Pi.add_apply]
  split_ifs <;> first | (exfalso; omega) | ring

theorem main (n : ℕ) (h_n : 6 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.filiformLieBracketM2 n ℂ) ≤ (2 * n - 4) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  rw [tensor_eq]
  have h := hpd_add (tfam_hpd n 0 1 (n - 2) rfl) (tfam_hpd n 1 2 (n - 4) rfl)
  exact h.borderRank_le.trans (by omega)

end FiliformLieAlgebrasM2.R004398