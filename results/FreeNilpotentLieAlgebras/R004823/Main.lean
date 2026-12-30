import Catalogue.FreeNilpotentLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! The bracket of the free nilpotent Lie algebra of rank two and class three has border rank five
over `ℂ`. In the Hall basis `x, y, z = [x, y], u = [x, z], v = [y, z]` the bracket of the span of
`x, y, z` is the cross product with the outputs relabelled, which five products compute. The
degree-one Koszul flattening of the restriction of the first factor to `x, y, z` has rank nine,
so the border rank is at least five. -/

namespace FreeNilpotentLieAlgebras.R004823
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` be an integer tensor of rank at most
`r`, and let `w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where
`w₁ i + w₂ j < w₃ o` and equals `D T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face,
then `T` has border rank at most `r` over every field in which `D` is nonzero. -/
theorem borderRank_le_of_weighted {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k ℤ)
    (A : Fin r → Fin m → ℤ) (B : Fin r → Fin n → ℤ) (C : Fin r → Fin k → ℤ) (D : ℤ)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = D * T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) (hD : (D : F) ≠ 0) :
    borderRank (fun i j o => (T i j o : F)) ≤ r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k ℤ := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C ((M i j o : F) / D) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega), Int.cast_zero]
      · rw [h', Nat.sub_self, pow_zero, mul_one, show M i j o = D * T i j o from heq i j o h'.symm,
          Int.cast_mul, mul_div_cancel_left₀ _ hD]
    · rw [eval_zero, hT i j o (by omega), Int.cast_zero]
  · exact
    { a := fun t i => (A t i : FractionRing F[X]) * tF F ^ w₁ i
      b := fun t j => (B t j : FractionRing F[X]) * tF F ^ w₂ j
      c := fun t o => (C t o : FractionRing F[X]) / D * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, (A t i : FractionRing F[X]) * tF F ^ w₁ i *
            ((B t j : FractionRing F[X]) * tF F ^ w₂ j) *
            ((C t o : FractionRing F[X]) / D * (tF F ^ w₃ o)⁻¹) =
            ((M i j o : ℤ) : FractionRing F[X]) / D * (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, map_div₀, map_intCast, map_intCast,
            ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }


theorem hl : (FreeNilpotentLieAlgebras.hallList 2 3).length = 5 := by decide

/-- The Hall basis element of index `k`. -/
def e (k : Fin 5) : Fin (FreeNilpotentLieAlgebras.hallList 2 3).length := Fin.cast hl.symm k

/-- First factors of the five products. -/
def Atab : List (List ℤ) := [[1,0,0,0,0],[0,1,0,0,0],[1,0,1,0,0],[1,1,1,0,0],[0,0,1,0,0]]

/-- Second factors of the five products. -/
def Btab : List (List ℤ) := [[0,1,0,0,0],[1,0,0,0,0],[0,1,1,0,0],[0,0,1,0,0],[1,1,1,0,0]]

/-- Output vectors of the five products. -/
def Ctab : List (List ℤ) := [[0,0,1,-1,1],[0,0,-1,0,0],[0,0,0,1,-1],[0,0,0,0,1],[0,0,0,-1,0]]

/-- The table `L` as a function of a product and a basis index. -/
def tab (L : List (List ℤ)) (t : Fin 5) (i : Fin (FreeNilpotentLieAlgebras.hallList 2 3).length) : ℤ :=
  (L.getD t.val []).getD i.val 0

theorem tensor_cast : FreeNilpotentLieAlgebras.tensor 2 3 ℂ =
    fun a b c => ((FreeNilpotentLieAlgebras.tensor 2 3 ℤ a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [FreeNilpotentLieAlgebras.tensor, Int.cast_list_sum, List.map_map, Int.cast_id]
  rfl

theorem upper : borderRank (FreeNilpotentLieAlgebras.tensor 2 3 ℂ) ≤ 5 := by
  rw [tensor_cast]
  exact borderRank_le_of_weighted ℂ _ (tab Atab) (tab Btab) (tab Ctab) 1 (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem lower : 5 ≤ borderRank (FreeNilpotentLieAlgebras.tensor 2 3 ℂ) := by
  rw [tensor_cast]
  have h := le_borderRank_of_int_koszul ℂ (FreeNilpotentLieAlgebras.tensor 2 3 ℤ)
    (fun (i : Fin 3) x => if i.val = x.val then 1 else 0)
    ![(0, e 0), (0, e 1), (0, e 2), (1, e 0), (1, e 1), (1, e 2), (2, e 0), (2, e 1), (2, e 2)]
    ![((0, 1), e 2), ((0, 1), e 3), ((0, 1), e 4), ((0, 2), e 2), ((0, 2), e 3), ((0, 2), e 4),
      ((1, 2), e 2), ((1, 2), e 3), ((1, 2), e 4)]
    ![![-1, 0, 0, 0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, -2, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -2, 0], ![-1, 0, 0, 0, 1, 0, 0, 0, -1], ![0, -2, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, -2, 0, 0, 0, 0, 0], ![1, 0, 0, 0, -1, 0, 0, 0, -1]]
    2 (by decide +kernel) (by norm_num)
  omega

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.freeNilpotentLieBracket 2 3 ℂ) = 5 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  exact le_antisymm upper lower

end FreeNilpotentLieAlgebras.R004823