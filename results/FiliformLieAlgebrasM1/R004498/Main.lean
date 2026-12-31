import Catalogue.FiliformLieAlgebrasM1
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! The bracket of the filiform Lie algebra `𝔪_1(2k)` has border rank at most `4k - 3 ≤ 5k - 6` over
`ℂ` for `k ≥ 3`. It is the sum of the brackets `[e_1, e_i] = e_{i+1}`, extended by antisymmetry, and
the pairing `[e_j, e_{2k+1-j}] = (-1)^{j+1} e_{2k}`. For the first, the products
`(e_1 - e_b) ⊗ (e_1 + e_b) ⊗ e_{b+1}` over `2 ≤ b ≤ 2k - 1`, together with `e_1 ⊗ e_1 ⊗ (-∑ e_c)`, give,
with the weight `0` on `e_1` and `1` elsewhere, a degeneration of length `2k - 1`. The pairing has
values only in `e_{2k}` and rank `2k - 2`, and degenerations add. -/

namespace FiliformLieAlgebrasM1.R004498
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

/-- The brackets `[e_j, e_{2k+1-j}] = (-1)^{j+1} e_{2k}` for `2 ≤ j ≤ k`, extended by antisymmetry, with
`e_i` at index `i - 1`. -/
def Tpair (k : ℕ) : Tensor (2 * k) (2 * k) (2 * k) ℂ := fun a b c =>
  (if 2 ≤ (a : ℕ) + 1 ∧ (a : ℕ) + 1 ≤ k ∧ (b : ℕ) + 1 = 2 * k + 1 - ((a : ℕ) + 1) ∧ (c : ℕ) + 1 = 2 * k then
    (-1) ^ ((a : ℕ) + 1 + 1) else 0) -
  (if 2 ≤ (b : ℕ) + 1 ∧ (b : ℕ) + 1 ≤ k ∧ (a : ℕ) + 1 = 2 * k + 1 - ((b : ℕ) + 1) ∧ (c : ℕ) + 1 = 2 * k then
    (-1) ^ ((b : ℕ) + 1 + 1) else 0)

/-- One product for each of the `2k - 2` rows `e_2, …, e_{2k-1}` of the pairing. -/
theorem tpair_hpd (k : ℕ) (hk : 2 ≤ k) : HasPolynomialDegeneration (Tpair k) (2 * k - 2) := by
  refine HasPolynomialDegeneration.of_decomposition
    { a := fun t i => if (i : ℕ) = t + 1 then 1 else 0
      b := fun t j => Tpair k ⟨t + 1, by omega⟩ j ⟨2 * k - 1, by omega⟩
      c := fun t o => if (o : ℕ) = 2 * k - 1 then 1 else 0
      coefficients := fun i j o => ?_ }
  have hi := i.isLt
  have hj := j.isLt
  have ho := o.isLt
  by_cases hr : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 2 * k - 2
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · have e : (i : ℕ) - 1 + 1 = i := by omega
      simp only [e, ↓reduceIte, one_mul]
      by_cases hc : (o : ℕ) = 2 * k - 1
      · simp only [hc, ↓reduceIte, mul_one]
        congr 1
        all_goals exact Fin.ext (by simp only; omega)
      · simp only [hc, ↓reduceIte, mul_zero, Tpair]
        split_ifs <;> first | (exfalso; omega) | ring
    · intro t _ ht
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by
        intro h; exact ht (Fin.ext (by simp only; omega)))), zero_mul, zero_mul]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [Tpair]
      split_ifs <;> first | (exfalso; omega) | ring
    · intro t _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := t.isLt; omega)), zero_mul, zero_mul]

theorem tensor_eq (k : ℕ) : FiliformLieAlgebrasM1.tensor k ℂ = Tfam (2 * k) 0 1 + Tpair k := by
  funext a b c
  have := a.isLt
  have := b.isLt
  have := c.isLt
  simp only [FiliformLieAlgebrasM1.tensor, FiliformLieAlgebrasM1.listed, Tfam, Tpair, Pi.add_apply]
  split_ifs <;> first | (exfalso; omega) | ring

theorem main (k : ℕ) (h_k : 3 ≤ k) :
    OpenTanuki.bilinearBorderRank (Catalogue.filiformLieBracketM1 k ℂ) ≤ (5 * k - 6) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  rw [tensor_eq]
  have h := hpd_add (tfam_hpd (2 * k) 0 1 (2 * k - 2) rfl) (tpair_hpd k (by omega))
  exact h.borderRank_le.trans (by omega)

end FiliformLieAlgebrasM1.R004498