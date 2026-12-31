import Catalogue.IwahoriHeckeAlgebras
import Mathlib.Data.List.Indexes
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the Iwahori-Hecke algebra of `S_3` at `q = -1` has border rank at most nine
over `ℂ`. The central idempotents `3 + 2 T_1 + 2 T_2 + T_12 + T_21` and its complement split the
algebra into a block isomorphic to `M_2` and a block isomorphic to `ℂ[x]/(x²)`, with a rational change
of basis. In the new basis, Strassen's seven products compute the first block and two terms of a
degeneration the second, so the border rank is at most `7 + 2`. -/

namespace IwahoriHeckeAlgebras.R004607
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


/-- The structure constants at `q = -1` as integers. -/
def T : Tensor (IwahoriHeckeAlgebras.TypeA.perms 3).length (IwahoriHeckeAlgebras.TypeA.perms 3).length
    (IwahoriHeckeAlgebras.TypeA.perms 3).length ℤ := fun a b c =>
  ((IwahoriHeckeAlgebras.TypeA.structurePoly 3 a b c).mapIdx fun k (t : ℤ) => t * (-1) ^ k).sum


theorem cast_sum_mapIdx (L : List ℤ) :
    (((L.mapIdx fun k (t : ℤ) => t * (-1) ^ k).sum : ℤ) : ℂ) =
      (L.mapIdx fun k (t : ℤ) => (t : ℂ) * (-1 : ℂ) ^ k).sum := by
  rw [List.mapIdx_eq_ofFn, List.mapIdx_eq_ofFn, List.sum_ofFn, List.sum_ofFn]
  push_cast
  rfl

theorem tensor_cast : IwahoriHeckeAlgebras.TypeA.tensor 3 ℂ (-1) =
    fun a b c => ((T a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [IwahoriHeckeAlgebras.TypeA.tensor, T]
  exact (cast_sum_mapIdx _).symm


/-- A change of basis bounds border rank: if `g T` is the image of `T'` under integer matrices, then
`T` has border rank at most that of `T'` over every field in which `g` is nonzero. -/
theorem borderRank_le_of_transform_int {m n k m' n' k' : ℕ} (F : Type*) [Field F]
    (T : Tensor m n k ℤ) (T' : Tensor m' n' k' ℤ) (P : Matrix (Fin m) (Fin m') ℤ)
    (Q : Matrix (Fin n) (Fin n') ℤ) (S : Matrix (Fin k) (Fin k') ℤ) (g : ℤ) (hg : (g : F) ≠ 0)
    (h : ∀ i j o, g * T i j o = ∑ a, P i a * ∑ b, Q j b * ∑ c, S o c * T' a b c) :
    borderRank (fun i j o => (T i j o : F)) ≤ borderRank (fun i j o => (T' i j o : F)) := by
  have e : (fun i j o => (T i j o : F)) = Tensor.transform (fun i j o => (T' i j o : F))
      (P.map (Int.castRingHom F)) (Q.map (Int.castRingHom F)) ((g : F)⁻¹ • S.map (Int.castRingHom F)) := by
    funext i j o
    rw [Tensor.transform_apply]
    have hc := congrArg (fun z : ℤ => (z : F)) (h i j o)
    push_cast at hc
    rw [show (T i j o : F) = (g : F)⁻¹ * ((g : F) * (T i j o : F)) by field_simp, hc]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e]
  exact borderRank_transform_le _ _ _ _

/-- The structure constants in the new basis `e_11, e_12, e_21, e_22, f, x` of `M_2 × ℂ[x]/(x²)`. -/
def Tn : Tensor 6 6 6 ℤ := ![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0]]]

/-- `96` times the inverse of the change of basis. -/
def Pmat (i : Fin (IwahoriHeckeAlgebras.TypeA.perms 3).length) (a : Fin 6) : ℤ :=
  (([[96, 0, 0, 96, 96, 0], [96, -768, 48, -288, -96, 32], [-108, -48, 3, -84, -96, 32], [-132, 1008, -39, 228, 96, -64], [-132, 624, -63, 228, 96, -64], [180, -816, 51, -180, -96, 96]] : List (List ℤ)).getD i.val []).getD a.val 0

/-- `32` times the transpose of the change of basis. -/
def Smat (o : Fin (IwahoriHeckeAlgebras.TypeA.perms 3).length) (c : Fin 6) : ℤ :=
  (([[-32, 0, 0, -32, 96, 96], [32, 16, -256, -96, 64, 96], [-36, 1, -16, -28, 64, 96], [44, 21, -208, -76, 32, 96], [44, 13, -336, -76, 32, 96], [60, 17, -272, -60, 0, 96]] : List (List ℤ)).getD o.val []).getD c.val 0

theorem change : ∀ i j o, (294912 : ℤ) * T i j o = ∑ a, Pmat i a * ∑ b, Pmat j b * ∑ c, Smat o c * Tn a b c := by
  decide +kernel

/-- The table `L` as a function of a term and an index. -/
def tab (L : List (List ℤ)) (t : Fin 9) (i : Fin 6) : ℤ := (L.getD t.val []).getD i.val 0

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.iwahoriHeckeMultiplicationTypeA 3 ℂ (-1 : ℂ)) ≤ 9 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  rw [tensor_cast]
  refine (borderRank_le_of_transform_int ℂ T Tn Pmat Pmat Smat 294912 (by norm_num) change).trans ?_
  exact borderRank_le_of_weighted ℂ Tn (tab [[1, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 1, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1]]) (tab [[1, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, -1, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1]]) (tab [[1, 0, 0, 1, 0, 0], [0, 0, 1, -1, 0, 0], [0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, 1]]) 1
    (fun i => ([0, 0, 0, 0, 0, 1] : List ℕ).getD i.val 0) (fun i => ([0, 0, 0, 0, 0, 1] : List ℕ).getD i.val 0)
    (fun i => ([0, 0, 0, 0, 0, 1] : List ℕ).getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

end IwahoriHeckeAlgebras.R004607