import Catalogue.DifferentiationNovikovAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Basic

/-! The product `f ∘ g := f g'` on `F[x]/(x^p)`, over a field `F` of characteristic `p`, has border
rank `p`. With the weights `i` on the first two factors `x^i` and `k + 1` on the output `x^k`, the
structure tensor `x^i ∘ x^j = j x^{i+j-1}` lives on the face `i + j = k + 1`. The `p` elements
`x_l := l`, `l < p`, of the prime field are distinct; the products of `∑_i x_l^i (x^i)*` and
`∑_j j x_l^{j-1} (x^j)*` with the vectors `∑_k c_{k l} x^k`, where `c` inverts the Vandermonde
matrix of the nodes, sum to a tensor that agrees with the structure tensor on and below that face,
which gives the upper bound. The products `x^k ∘ x = x^k` give an identity submatrix of size `p` in
the third flattening. -/

namespace DifferentiationNovikovAlgebras.R004378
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

theorem vand_inv (F : Type*) [Field F] {N : ℕ} (v : Fin N → F) (hv : Function.Injective v) :
    ∃ Cv : Matrix (Fin N) (Fin N) F,
      ∀ e' e : Fin N, ∑ l, Cv e' l * v l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde v)⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h

theorem upper (p : ℕ) (F : Type*) [Field F] [CharP F p] :
    borderRank (DifferentiationNovikovAlgebras.tensor p F) ≤ p := by
  have hv : Function.Injective (fun l : Fin p => ((l : ℕ) : F)) := by
    intro a b h
    have h' := (CharP.natCast_eq_natCast F p).mp h
    exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'; exact h')
  obtain ⟨Cv, hCv⟩ := vand_inv F _ hv
  have key : ∀ (a b : ℕ) (c : Fin p), 1 ≤ b → (hab : a + b - 1 < p) →
      ∑ l : Fin p, ((l : ℕ) : F) ^ a * ((b : F) * ((l : ℕ) : F) ^ (b - 1)) * Cv c l =
        (b : F) * (if c = ⟨a + b - 1, hab⟩ then 1 else 0) := by
    intro a b c hb hab
    rw [← hCv c ⟨a + b - 1, hab⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : ((⟨a + b - 1, hab⟩ : Fin p) : ℕ) = a + (b - 1) := by simp only; omega
    rw [e, pow_add]
    ring
  refine borderRank_le_of_weightedF F _
    (fun l a => ((l : ℕ) : F) ^ (a : ℕ))
    (fun l b => ((b : ℕ) : F) * ((l : ℕ) : F) ^ ((b : ℕ) - 1))
    (fun l c => Cv c l)
    (fun a => (a : ℕ)) (fun b => (b : ℕ)) (fun c => (c : ℕ) + 1) ?_ ?_ ?_
  · intro a b c h
    rcases Nat.eq_zero_or_pos (b : ℕ) with hb | hb
    · simp [hb]
    · rw [key a b c hb (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by
        intro h'; simp only [Fin.ext_iff] at h'; omega)), mul_zero]
  · intro a b c h
    simp only [DifferentiationNovikovAlgebras.tensor]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rcases Nat.eq_zero_or_pos (b : ℕ) with hb | hb
    · simp [hb]
    · rw [key a b c hb (by omega), ite_eq_left_of_eq_true _ _ (eq_true (by
        simp only [Fin.ext_iff]; omega)), mul_one]
  · intro a b c h
    simp only [DifferentiationNovikovAlgebras.tensor]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem lower (p : ℕ) (F : Type*) [Field F] (h_p : 3 ≤ p) :
    p ≤ borderRank (DifferentiationNovikovAlgebras.tensor p F) := by
  refine le_borderRank_of_selection_third _ (fun o => (o, ⟨1, by omega⟩)) fun o o' => ?_
  simp only [DifferentiationNovikovAlgebras.tensor, Fin.ext_iff]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · rfl

theorem main (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_p : 3 ≤ p) :
    OpenTanuki.bilinearBorderRank (Catalogue.differentiationNovikovProduct p F) = (p) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  exact le_antisymm (upper p F) (lower p F h_p)

end DifferentiationNovikovAlgebras.R004378