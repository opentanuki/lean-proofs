import Catalogue.TruncatedFreeAssociativeAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Catalogue.Schoolbook
import Catalogue.Properties.TruncatedFreeAssociativeAlgebras

namespace TruncatedFreeAssociativeAlgebras.R003781
open OpenTanuki Catalogue

/-! In the basis of words of `F⟨x_1, …, x_r⟩_{≤ d}` every structure constant is `0` or `1`, and the
coordinate of a word `w` of length `l` is the sum of the `l + 1` products `x_u y_v` over the
factorizations `w = uv`. Computing it term by term takes `2(l + 1) - 1` operations, and summing
over the `r^l` words of each length `l ≤ d` gives `2 ∑_j (j + 1) r^j - (1 + r + ⋯ + r^d)`. -/

open TruncatedFreeAssociativeAlgebras

theorem word_ext' {r d : ℕ} {u v : Word r d} (h1 : (u.1 : ℕ) = v.1) (h2 : (u.2 : ℕ) = v.2) :
    u = v := by
  obtain ⟨l, N⟩ := u
  obtain ⟨l', N'⟩ := v
  simp only at h1 h2
  obtain rfl : l = l' := Fin.ext h1
  obtain rfl : N = N' := Fin.ext h2
  rfl

/-- The factorization of `w` whose first factor has length `l`. -/
def split {r d : ℕ} (hr : 1 ≤ r) (w : Word r d) (l : Fin ((w.1 : ℕ) + 1)) : Word r d × Word r d :=
  (⟨⟨l, by have := l.isLt; have := w.1.isLt; omega⟩,
      ⟨(w.2 : ℕ) / r ^ ((w.1 : ℕ) - l), by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show (w.1 : ℕ) - l + l = w.1 by have := l.isLt; omega]
        exact w.2.isLt⟩⟩,
    ⟨⟨(w.1 : ℕ) - l, by have := w.1.isLt; omega⟩,
      ⟨(w.2 : ℕ) % r ^ ((w.1 : ℕ) - l), Nat.mod_lt _ (by positivity)⟩⟩)

/-- A word of length `l` has exactly `l + 1` factorizations `w = uv`. -/
theorem card_factorizations {r d : ℕ} (hr : 1 ≤ r) (w : Word r d) :
    ((Finset.univ : Finset (Word r d × Word r d)).filter (fun p => IsConcat r d p.1 p.2 w)).card =
      (w.1 : ℕ) + 1 := by
  classical
  have hinj : Function.Injective (split hr w) := by
    intro l l' h
    have := congrArg (fun p : Word r d × Word r d => (p.1.1 : ℕ)) h
    exact Fin.ext this
  rw [show (Finset.univ : Finset (Word r d × Word r d)).filter (fun p => IsConcat r d p.1 p.2 w) =
      Finset.univ.image (split hr w) from ?_]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨u.1, by omega⟩, ?_⟩
    have hv : (w.1 : ℕ) - u.1 = v.1 := by omega
    have hvlt : (v.2 : ℕ) < r ^ (v.1 : ℕ) := v.2.isLt
    have hpos : 0 < r ^ (v.1 : ℕ) := by positivity
    refine Prod.ext (word_ext' rfl ?_) (word_ext' (by simp only [split]; omega) ?_)
    · simp only [split, hv, ← h2]
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hvlt, add_zero]
    · simp only [split, hv, ← h2]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvlt]
  · rintro ⟨l, hl⟩
    simp only [split, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    have := l.isLt
    refine ⟨by dsimp only; omega, ?_⟩
    exact Nat.div_add_mod' _ _

theorem sum_mul_sq (r : ℚ) (d : ℕ) :
    (∑ l ∈ Finset.range (d + 1), r ^ l * (2 * (l : ℚ) + 1)) * (r - 1) ^ 2 =
      2 * (((d : ℚ) + 1) * r ^ (d + 2) - ((d : ℚ) + 2) * r ^ (d + 1) + 1) -
        (r ^ (d + 1) - 1) * (r - 1) := by
  induction d with
  | zero => simp; ring
  | succ d ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

theorem sum_closed (r : ℚ) (hr : r ≠ 1) (d : ℕ) :
    ∑ l ∈ Finset.range (d + 1), r ^ l * (2 * (l : ℚ) + 1) =
      (2 * ((((d : ℚ) + 1) * r ^ (d + 2) - ((d : ℚ) + 2) * r ^ (d + 1)) + 1)) / (r - 1) ^ 2 -
        (r ^ (d + 1) - 1) / (r - 1) := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have key : (2 * ((((d : ℚ) + 1) * r ^ (d + 2) - ((d : ℚ) + 2) * r ^ (d + 1)) + 1)) / (r - 1) ^ 2 -
        (r ^ (d + 1) - 1) / (r - 1) =
      (2 * (((d : ℚ) + 1) * r ^ (d + 2) - ((d : ℚ) + 2) * r ^ (d + 1) + 1) -
        (r ^ (d + 1) - 1) * (r - 1)) / (r - 1) ^ 2 := by
    field_simp
  rw [key, ← sum_mul_sq r d, mul_div_assoc, div_self (pow_ne_zero _ hr'), mul_one]

/-- A sum over the words of a function of their length. -/
theorem sum_words_len (r d : ℕ) (g : ℕ → ℚ) :
    ∑ w : Word r d, g w.1 = ∑ l ∈ Finset.range (d + 1), (r : ℚ) ^ l * g l := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun l => (r : ℚ) ^ l * g l) (d + 1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

theorem main (r d : ℕ) (h_r : 2 ≤ r) (h_d : 3 ≤ d) :
    ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.TruncatedFreeAssociativeAlgebras.basis r d ℂ) (Catalogue.TruncatedFreeAssociativeAlgebras.basis r d ℂ) (Catalogue.TruncatedFreeAssociativeAlgebras.basis r d ℂ) (Catalogue.truncatedFreeAssociativeMultiplication r d ℂ)) : ℕ) : ℚ) ≤ ((((2 : ℚ) * (((((d : ℚ) + (1 : ℚ)) * ((r : ℚ) ^ (d + 2))) - (((d : ℚ) + (2 : ℚ)) * ((r : ℚ) ^ (d + 1)))) + (1 : ℚ))) / (((r : ℚ) - (1 : ℚ)) ^ 2)) - ((((r : ℚ) ^ (d + 1)) - (1 : ℚ)) / ((r : ℚ) - (1 : ℚ)))) := by
  classical
  have _ := h_d
  have hr1 : 1 ≤ r := by omega
  let T := TruncatedFreeAssociativeAlgebras.tensor r d ℂ
  let Tz : Tensor (∑ l : Fin (d + 1), r ^ (l : ℕ)) (∑ l : Fin (d + 1), r ^ (l : ℕ))
      (∑ l : Fin (d + 1), r ^ (l : ℕ)) ℤ := fun a b c =>
    if IsConcat r d (wordEquiv r d a) (wordEquiv r d b) (wordEquiv r d c) then 1 else 0
  have hT : ∀ a b c, T a b c = (Tz a b c : ℂ) := by
    intro a b c
    simp only [T, Tz, tensor_apply]
    split_ifs <;> simp
  have h01 : ∀ a b c, Tz a b c = 0 ∨ Tz a b c = 1 := by
    intro a b c
    simp only [Tz]
    split_ifs <;> simp
  have hcoord : coordinatePolynomialsIn (TruncatedFreeAssociativeAlgebras.basis r d ℂ)
      (TruncatedFreeAssociativeAlgebras.basis r d ℂ) (TruncatedFreeAssociativeAlgebras.basis r d ℂ)
      (truncatedFreeAssociativeMultiplication r d ℂ) = T.bilinearPolynomial := by
    unfold coordinatePolynomialsIn
    exact congrArg Tensor.bilinearPolynomial StructAlg.structureTensor_basis
  have h := Tensor.totalComplexity_le_schoolbook Tz T hT h01
  have hcount : ∀ o, (Finset.univ.filter fun ij : Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) ×
      Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) => Tz ij.1 ij.2 o = 1).card =
      ((wordEquiv r d o).1 : ℕ) + 1 := by
    intro o
    rw [← card_factorizations hr1 (wordEquiv r d o)]
    refine Finset.card_bij (fun ij _ => (wordEquiv r d ij.1, wordEquiv r d ij.2)) ?_ ?_ ?_
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tz] at hij ⊢
      split_ifs at hij with hc
      · exact hc
      · simp at hij
    · intro ij _ ij' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((wordEquiv r d).injective h.1) ((wordEquiv r d).injective h.2)
    · intro p hp
      refine ⟨((wordEquiv r d).symm p.1, (wordEquiv r d).symm p.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simp [Tz, hp]
      · simp
  rw [hcoord]
  refine le_trans (Nat.cast_le.mpr h) ?_
  simp only [hcount]
  rw [Nat.cast_sum]
  have h2 : ∀ o : Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)),
      (((2 * (((wordEquiv r d o).1 : ℕ) + 1) - 1 : ℕ)) : ℚ) =
        2 * (((wordEquiv r d o).1 : ℕ) : ℚ) + 1 := by
    intro o
    rw [show 2 * (((wordEquiv r d o).1 : ℕ) + 1) - 1 = 2 * ((wordEquiv r d o).1 : ℕ) + 1 by omega]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun o _ => h2 o]
  rw [(wordEquiv r d).sum_comp (fun w => 2 * ((w.1 : ℕ) : ℚ) + 1)]
  rw [sum_words_len r d (fun l => 2 * (l : ℚ) + 1), sum_closed (r : ℚ) (by norm_cast; omega) d]

end TruncatedFreeAssociativeAlgebras.R003781