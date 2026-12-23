import OpenTanuki.Catalogue.DiagonalMinor
import OpenTanuki.Border.Degeneration
import Mathlib.Basic.Real.Basic

/-! The Mendelian gametic algebra with `n` alleles has basis `e_1, …, e_n` and products
`e_i e_j = (e_i + e_j) / 2`. In the basis `f_1 = e_1`, `f_k = e_k - e_1` its products are
`f_1 f_1 = f_1`, `f_1 f_k = f_k f_1 = f_k / 2`, and `f_k f_l = 0` for `k, l ≥ 2`. The family
`∑ k, (f_1 + t f_k)ᵀ ⊗ (f_1 + t f_k)ᵀ ⊗ f_k / (2 t) + f_1ᵀ ⊗ f_1ᵀ ⊗ (f_1 - ∑ k, f_k / (2 t))`
is a polynomial degeneration of length `n`. The first flattening has a diagonal minor of size
`n`, so over the real numbers the border rank is `n`; the identity of the degeneration is checked
for `n = 2, 3, 4`. -/

namespace OpenTanuki

open Polynomial

/-- The structure tensor of the Mendelian gametic algebra with `n` alleles. -/
noncomputable def Tensor.gametic {R : Type*} [Field R] (n : ℕ) : Tensor n n n R :=
  fun i j o => ((if o = i then 1 else 0) + (if o = j then 1 else 0)) / 2

/-- Over a field in which `2` is invertible, the gametic algebra with `n ≥ 2` alleles has border
rank at least `n`. -/
theorem Tensor.le_borderRank_gametic {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (m : ℕ) :
    m + 2 ≤ borderRank (Tensor.gametic (R := F) (m + 2)) := by
  refine le_borderRank_of_diagonal_first _ id (fun i => (i + 1, i)) (fun _ => 1 / 2)
    (fun _ => by simpa using h2) fun t t' => ?_
  have hne : t' ≠ t' + 1 := by simp
  by_cases ht : t = t'
  · subst ht
    simp [Tensor.gametic, hne]
  · simp [Tensor.gametic, hne, ht, Ne.symm ht]

namespace Gametic

/-- The variable `t` in the field of rational functions over the real numbers. -/
noncomputable def tR : FractionRing ℝ[X] := algebraMap ℝ[X] _ X

theorem algebraMap_X_eq : algebraMap ℝ[X] (FractionRing ℝ[X]) X = tR := rfl

theorem algebraMap_C_eq (c : ℝ) :
    algebraMap ℝ[X] (FractionRing ℝ[X]) (C c) = algebraMap ℝ (FractionRing ℝ[X]) c := by
  rw [IsScalarTower.algebraMap_apply ℝ ℝ[X] (FractionRing ℝ[X]), Polynomial.algebraMap_eq]

theorem tR_ne_zero : tR ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective ℝ[X] (FractionRing ℝ[X]) (h.trans (map_zero _).symm))

/-- The family over `ℝ[t]` whose value at zero is the gametic tensor with `m + 1` alleles. -/
noncomputable def family (m : ℕ) : Tensor (m + 1) (m + 1) (m + 1) ℝ[X] := fun i j o =>
  C (Tensor.gametic (R := ℝ) (m + 1) i j o) +
    X * C (if i = j ∧ i ≠ 0 then ((if o = i then 1 else 0) - (if o = 0 then 1 else 0)) / 2 else 0)

theorem family_eval (m : ℕ) (i j o : Fin (m + 1)) :
    (family m i j o).eval 0 = Tensor.gametic (R := ℝ) (m + 1) i j o := by
  simp [family]

/-- The decomposition of the family over the rational functions with `m + 1` terms. -/
noncomputable def decomposition (m : ℕ) :
    Fin (m + 1) → (Fin (m + 1) → FractionRing ℝ[X]) × (Fin (m + 1) → FractionRing ℝ[X]) :=
  Fin.lastCases (fun _ => 1, fun o =>
      (if o = 0 then 1 else 0) - ∑ k : Fin m, ((if o = k.succ then 1 else 0) -
        (if o = 0 then 1 else 0)) / (2 * tR))
    fun k => (fun i => 1 + tR * (if i = k.succ then 1 else 0),
      fun o => ((if o = k.succ then 1 else 0) - (if o = 0 then 1 else 0)) / (2 * tR))

theorem decomposition_last (m : ℕ) : decomposition m (Fin.last m) = (fun _ => 1, fun o =>
      (if o = 0 then 1 else 0) - ∑ k : Fin m, ((if o = k.succ then 1 else 0) -
        (if o = 0 then 1 else 0)) / (2 * tR)) := by
  simp [decomposition]

theorem decomposition_castSucc (m : ℕ) (k : Fin m) : decomposition m k.castSucc =
    (fun i => 1 + tR * (if i = k.succ then 1 else 0),
      fun o => ((if o = k.succ then 1 else 0) - (if o = 0 then 1 else 0)) / (2 * tR)) := by
  simp [decomposition]

end Gametic

open Gametic

/-- The checked identity of the degeneration for a given number of alleles. -/
theorem Tensor.gametic_hasPolynomialDegeneration_of (m : ℕ)
    (h : ∀ i j o : Fin (m + 1), algebraMap ℝ[X] (FractionRing ℝ[X]) (family m i j o) =
      ∑ t, (decomposition m t).1 i * (decomposition m t).1 j * (decomposition m t).2 o) :
    HasPolynomialDegeneration (Tensor.gametic (R := ℝ) (m + 1)) (m + 1) :=
  ⟨family m, family_eval m, ⟨
    { a := fun t => (decomposition m t).1
      b := fun t => (decomposition m t).1
      c := fun t => (decomposition m t).2
      coefficients := h }⟩⟩

theorem Tensor.gametic_identity_two : ∀ i j o : Fin 2,
    algebraMap ℝ[X] (FractionRing ℝ[X]) (family 1 i j o) =
      ∑ t, (decomposition 1 t).1 i * (decomposition 1 t).1 j * (decomposition 1 t).2 o := by
  have hX := tR_ne_zero
  intro i j o
  simp only [Fin.sum_univ_castSucc, decomposition_last, decomposition_castSucc]
  fin_cases i <;> fin_cases j <;> fin_cases o <;>
    simp [family, Tensor.gametic, algebraMap_X_eq, algebraMap_C_eq, map_ofNat] <;> field_simp <;> ring

theorem Tensor.gametic_identity_three : ∀ i j o : Fin 3,
    algebraMap ℝ[X] (FractionRing ℝ[X]) (family 2 i j o) =
      ∑ t, (decomposition 2 t).1 i * (decomposition 2 t).1 j * (decomposition 2 t).2 o := by
  have hX := tR_ne_zero
  intro i j o
  simp only [Fin.sum_univ_castSucc, decomposition_last, decomposition_castSucc]
  fin_cases i <;> fin_cases j <;> fin_cases o <;>
    simp [family, Tensor.gametic, algebraMap_X_eq, algebraMap_C_eq, map_ofNat] <;> field_simp <;> ring

theorem Tensor.gametic_identity_four : ∀ i j o : Fin 4,
    algebraMap ℝ[X] (FractionRing ℝ[X]) (family 3 i j o) =
      ∑ t, (decomposition 3 t).1 i * (decomposition 3 t).1 j * (decomposition 3 t).2 o := by
  have hX := tR_ne_zero
  intro i j o
  simp only [Fin.sum_univ_castSucc, decomposition_last, decomposition_castSucc]
  fin_cases i <;> fin_cases j <;> fin_cases o <;>
    simp [family, Tensor.gametic, algebraMap_X_eq, algebraMap_C_eq, map_ofNat] <;> field_simp <;> ring

/-- Over the real numbers, the gametic algebra with 2 alleles has border rank 2. -/
theorem Tensor.borderRank_gametic_two : borderRank (Tensor.gametic (R := ℝ) 2) = 2 :=
  le_antisymm (Tensor.gametic_hasPolynomialDegeneration_of 1 Tensor.gametic_identity_two).borderRank_le
    (Tensor.le_borderRank_gametic (F := ℝ) two_ne_zero 0)

/-- Over the real numbers, the gametic algebra with 3 alleles has border rank 3. -/
theorem Tensor.borderRank_gametic_three : borderRank (Tensor.gametic (R := ℝ) 3) = 3 :=
  le_antisymm (Tensor.gametic_hasPolynomialDegeneration_of 2 Tensor.gametic_identity_three).borderRank_le
    (Tensor.le_borderRank_gametic (F := ℝ) two_ne_zero 1)

/-- Over the real numbers, the gametic algebra with 4 alleles has border rank 4. -/
theorem Tensor.borderRank_gametic_four : borderRank (Tensor.gametic (R := ℝ) 4) = 4 :=
  le_antisymm (Tensor.gametic_hasPolynomialDegeneration_of 3 Tensor.gametic_identity_four).borderRank_le
    (Tensor.le_borderRank_gametic (F := ℝ) two_ne_zero 2)

end OpenTanuki
