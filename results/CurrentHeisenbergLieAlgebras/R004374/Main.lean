import Catalogue.CurrentHeisenbergLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.DiagonalMinor
import OpenTanuki.Border.Degeneration
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field

/-! The bracket of the current Heisenberg Lie algebra `𝔥_{2m+1} ⊗ ℂ[t]/(t^2)` has border rank `4m`.
Its structure tensor is a relabelling of the Kronecker product of the structure tensor of
`ℂ[t]/(t^2)`, which has a degeneration of length `2` from the weight `deg` and the products
`(1 + t)(1 + t) t*` and `1 · 1 · (1* - t*)`, and the bracket tensor of `𝔥_{2m+1}`, which has rank
`2m` because only `x_1, …, y_m` bracket nontrivially. The `4m` elements `x_i t^s` and `y_i t^s` paired
with `(y_i, z t^s)` and `(x_i, z t^s)` give a diagonal submatrix with entries `±1` in the first
flattening. -/

namespace CurrentHeisenbergLieAlgebras.R004374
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


/-- The structure tensor of `F[t]/(t^2)`. -/
def P2 : Tensor 2 2 2 ℂ := fun s u v => if (s : ℕ) + u = v then 1 else 0

theorem d0 {x K : ℕ} (h : x < K) : x / K = 0 ∧ x % K = x :=
  ⟨Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h⟩

theorem d1 {x K : ℕ} (h1 : K ≤ x) (h2 : x < 2 * K) : x / K = 1 ∧ x % K = x - K := by
  have hK : 0 < K := by omega
  refine ⟨Nat.div_eq_of_lt_le (by omega) (by omega), ?_⟩
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem heis_rank (m : ℕ) : HasPolynomialDegeneration (HeisenbergLieAlgebras.tensor m ℂ) (2 * m) := by
  refine HasPolynomialDegeneration.of_decomposition
    { a := fun t i => if (i : ℕ) = t then 1 else 0
      b := fun t j => HeisenbergLieAlgebras.tensor m ℂ ⟨t, by omega⟩ j ⟨2 * m, by omega⟩
      c := fun t o => if (o : ℕ) = 2 * m then 1 else 0
      coefficients := fun i j o => ?_ }
  by_cases hi : (i : ℕ) < 2 * m
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [↓reduceIte, one_mul]
      by_cases ho : (o : ℕ) = 2 * m
      · simp only [ho, ↓reduceIte, mul_one]
        congr 1
        exact Fin.ext ho
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ho), mul_zero]
        simp only [HeisenbergLieAlgebras.tensor]
        split_ifs with h1 h2 <;> first | rfl | (exfalso; exact ho h1.1) | (exfalso; exact ho h2.1)
    · intro t _ ht
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h; exact ht (Fin.ext h.symm)))]
      simp
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [HeisenbergLieAlgebras.tensor]
      split_ifs <;> first | rfl | omega
    · intro t _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h; have := t.isLt; omega))]
      simp

theorem p2_hpd : HasPolynomialDegeneration P2 2 := by
  refine hpd_of_weightedF ℂ P2
    (fun l s => if l = 0 then 1 else if s = 0 then 1 else 0)
    (fun l s => if l = 0 then 1 else if s = 0 then 1 else 0)
    (fun l v => if l = 0 then (if v = 0 then 0 else 1) else (if v = 0 then 1 else -1))
    (fun s => (s : ℕ)) (fun s => (s : ℕ)) (fun s => (s : ℕ)) ?_ ?_ ?_ <;>
  · intro s u v h
    fin_cases s <;> fin_cases u <;> fin_cases v <;> simp_all [P2, Fin.sum_univ_two]

theorem tensor_eq (m : ℕ) : CurrentHeisenbergLieAlgebras.tensor m ℂ =
    (P2.kron (HeisenbergLieAlgebras.tensor m ℂ)).reindex (Fin.cast (by ring)) (Fin.cast (by ring))
      (Fin.cast (by ring)) := by
  funext a b c
  simp only [CurrentHeisenbergLieAlgebras.tensor, Tensor.reindex, Tensor.kron, P2,
    finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.val_cast]
  split_ifs with h1
  · rw [one_mul]
    rfl
  · rw [zero_mul]

theorem upper (m : ℕ) : borderRank (CurrentHeisenbergLieAlgebras.tensor m ℂ) ≤ 4 * m := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := p2_hpd.kron (heis_rank m)
  have h : HasPolynomialDegeneration (CurrentHeisenbergLieAlgebras.tensor m ℂ) (2 * (2 * m)) := by
    rw [tensor_eq]
    exact ⟨Q.reindex _ _ _, fun i j o => hQ _ _ _, ⟨d.reindex _ _ _⟩⟩
  exact h.borderRank_le.trans (by omega)

theorem T_val (m σ τ υ α β γ : ℕ) (hσ : σ < 2) (hτ : τ < 2) (hυ : υ < 2) (hα : α < 2 * m + 1)
    (hβ : β < 2 * m + 1) (hγ : γ < 2 * m + 1) :
    CurrentHeisenbergLieAlgebras.tensor m ℂ ⟨(2 * m + 1) * σ + α, by nlinarith⟩
      ⟨(2 * m + 1) * τ + β, by nlinarith⟩ ⟨(2 * m + 1) * υ + γ, by nlinarith⟩ =
      if σ + τ = υ then HeisenbergLieAlgebras.tensor m ℂ ⟨α, hα⟩ ⟨β, hβ⟩ ⟨γ, hγ⟩ else 0 := by
  have hK : 0 < 2 * m + 1 := by omega
  simp only [CurrentHeisenbergLieAlgebras.tensor, Nat.mul_add_div hK, Nat.mul_add_mod,
    Nat.div_eq_of_lt hα, Nat.div_eq_of_lt hβ, Nat.div_eq_of_lt hγ, Nat.mod_eq_of_lt hα,
    Nat.mod_eq_of_lt hβ, Nat.mod_eq_of_lt hγ, add_zero]

/-- The level `0` or `1` of the `t`-th element `x_i`, `y_i`, `x_i t`, `y_i t`. -/
def σ (m : ℕ) (t : Fin (4 * m)) : ℕ := if (t : ℕ) < 2 * m then 0 else 1

/-- The index in `𝔥_{2m+1}` of the `t`-th element. -/
def α (m : ℕ) (t : Fin (4 * m)) : ℕ := if (t : ℕ) < 2 * m then t else t - 2 * m

/-- The index of the partner `y_i` of `x_i` and `x_i` of `y_i`. -/
def β (m : ℕ) (t : Fin (4 * m)) : ℕ := if α m t < m then α m t + m else α m t - m

theorem σ_lt (m : ℕ) (t : Fin (4 * m)) : σ m t < 2 := by unfold σ; split_ifs <;> omega
theorem α_lt (m : ℕ) (t : Fin (4 * m)) : α m t < 2 * m := by
  have := t.isLt; unfold α; split_ifs <;> omega
theorem β_lt (m : ℕ) (t : Fin (4 * m)) : β m t < 2 * m := by
  have := α_lt m t; unfold β; split_ifs <;> omega

theorem lower (m : ℕ) : 4 * m ≤ borderRank (CurrentHeisenbergLieAlgebras.tensor m ℂ) := by
  refine le_borderRank_of_diagonal_first _
    (fun t => ⟨(2 * m + 1) * σ m t + α m t, by
      have := σ_lt m t; have := α_lt m t; interval_cases (σ m t) <;> omega⟩)
    (fun t => (⟨(2 * m + 1) * 0 + β m t, by have := β_lt m t; omega⟩,
      ⟨(2 * m + 1) * σ m t + 2 * m, by have := σ_lt m t; interval_cases (σ m t) <;> omega⟩))
    (fun t => if α m t < m then 1 else -1) (fun t => by split_ifs <;> norm_num) (fun t t' => ?_)
  rw [T_val m (σ m t) 0 (σ m t') (α m t) (β m t') (2 * m) (σ_lt m t) (by omega) (σ_lt m t')
    (by have := α_lt m t; omega) (by have := β_lt m t'; omega) (by omega)]
  have ht := t.isLt
  have ht' := t'.isLt
  simp only [HeisenbergLieAlgebras.tensor, Fin.ext_iff, σ, β, α, true_and]
  split_ifs <;> first | rfl | omega

theorem main (m : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.currentHeisenbergLieBracket m ℂ) = (4 * m) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  exact le_antisymm (upper m) (lower m)

end CurrentHeisenbergLieAlgebras.R004374