import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.BigOperators.Field

/-! The Lie bracket of the almost-abelian Lie algebra `F ⋉_D F^d`, with basis `e_0, …, e_d`,
brackets `[e_0, e_j] = ∑ i, D_{ij} e_i = -[e_j, e_0]`, and `[e_i, e_j] = 0` for `i, j ≥ 1`. If
`D = ∑ k, u_k w_kᵀ` has `r` terms, the bracket is `∑ k, (e_0 ⊗ w_k - w_k ⊗ e_0) ⊗ u_k`, and the
family `∑ k, (e_0 - t w_k) ⊗ (e_0 + t w_k) ⊗ u_k / t - e_0 ⊗ e_0 ⊗ ∑ k, u_k / t` is a
polynomial degeneration of length `r + 1`, so the border rank is at most `r + 1`. A triangular
submatrix of the first flattening with nonzero diagonal gives the matching lower bound. -/

namespace OpenTanuki

open Finset Polynomial

/-- A triangular `r × r` submatrix of the first flattening with nonzero diagonal entries gives
border rank at least `r`. -/
theorem le_borderRank_of_triangular_first {F : Type*} [Field F] {m n k r : ℕ}
    (T : Tensor m n k F) (s : Fin r → Fin m) (g : Fin r → Fin n × Fin k)
    (hdiag : ∀ t, T (s t) (g t).1 (g t).2 ≠ 0)
    (hlow : ∀ t t', t' < t → T (s t) (g t').1 (g t').2 = 0) : r ≤ borderRank T := by
  have hb := NaturalFlattening.flatFirst.le_borderRank_of_det_ne_zero T (q := r) s g (by
    rw [Matrix.det_of_isUpperTriangular]
    · exact prod_ne_zero_iff.mpr fun t _ => hdiag t
    · intro t t' h
      exact hlow t t' h)
  simpa using hb

variable {R : Type*} [CommRing R]

/-- The structure tensor of the almost-abelian Lie algebra `F ⋉_D F^d`, with `e_0` at index
zero and `e_j` at index `j`. -/
def Tensor.almostAbelian {d : ℕ} (D : Matrix (Fin d) (Fin d) R) : Tensor (d + 1) (d + 1) (d + 1) R :=
  fun x y z =>
    Fin.cases (Fin.cases 0 (fun j => Fin.cases 0 (fun i => D i j) z) y)
      (fun j => Fin.cases (Fin.cases 0 (fun i => -D i j) z) (fun _ => 0) y) x

namespace Tensor

variable {d : ℕ} (D : Matrix (Fin d) (Fin d) R)

@[simp] theorem almostAbelian_zero_zero (z : Fin (d + 1)) : almostAbelian D 0 0 z = 0 := by
  simp [almostAbelian]

@[simp] theorem almostAbelian_zero_succ_zero (j : Fin d) : almostAbelian D 0 j.succ 0 = 0 := by
  simp [almostAbelian]

@[simp] theorem almostAbelian_zero_succ_succ (j i : Fin d) : almostAbelian D 0 j.succ i.succ = D i j := by
  simp [almostAbelian]

@[simp] theorem almostAbelian_succ_zero_zero (j : Fin d) : almostAbelian D j.succ 0 0 = 0 := by
  simp [almostAbelian]

@[simp] theorem almostAbelian_succ_zero_succ (j i : Fin d) : almostAbelian D j.succ 0 i.succ = -D i j := by
  simp [almostAbelian]

@[simp] theorem almostAbelian_succ_succ (j j' : Fin d) (z : Fin (d + 1)) :
    almostAbelian D j.succ j'.succ z = 0 := by
  simp [almostAbelian]

end Tensor

/-- The vector with `0` at index zero followed by `v`. -/
private def lift {S : Type*} [Zero S] {d : ℕ} (v : Fin d → S) : Fin (d + 1) → S := Fin.cons 0 v

/-- If `D = ∑ k, u_k w_kᵀ` with `r` terms, the almost-abelian bracket has border rank at most
`r + 1`. -/
theorem Tensor.borderRank_almostAbelian_le {F : Type*} [Field F] {d r : ℕ}
    (D : Matrix (Fin d) (Fin d) F) (u w : Fin r → Fin d → F)
    (hD : ∀ i j, D i j = ∑ k, u k i * w k j) :
    borderRank (Tensor.almostAbelian D) ≤ r + 1 := by
  let L := FractionRing F[X]
  let ι : F[X] →+* L := algebraMap F[X] L
  let Q : Tensor (d + 1) (d + 1) (d + 1) F[X] := fun x y z =>
    C (Tensor.almostAbelian D x y z) - X * ∑ k, C (lift (w k) x * lift (w k) y * lift (u k) z)
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, ?_, ⟨?_⟩⟩
  · intro x y z
    simp [Q]
  · refine
      { a := Fin.lastCases (Fin.cons 1 fun _ => 0)
          (fun k => Fin.cons 1 fun j => -(ι X) * ι (C (w k j)))
        b := Fin.lastCases (Fin.cons 1 fun _ => 0)
          (fun k => Fin.cons 1 fun j => ι X * ι (C (w k j)))
        c := Fin.lastCases (fun o => -(∑ k, (Fin.cons 0 fun i => ι (C (u k i)) : Fin (d + 1) → L) o) / ι X)
          (fun k o => (Fin.cons 0 fun i => ι (C (u k i)) : Fin (d + 1) → L) o / ι X)
        coefficients := fun x y z => ?_ }
    have hX : ι X ≠ 0 := by
      intro h
      exact X_ne_zero (IsFractionRing.injective F[X] L (h.trans (map_zero ι).symm))
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
      simp [Q, lift, hD, map_sum, map_mul, map_neg]
    all_goals
      try simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    all_goals first
      | (refine Finset.sum_congr rfl fun k _ => ?_; field_simp; try ring)
      | rw [neg_div, Finset.sum_div, add_neg_cancel]

theorem Tensor.almostAbelian_map {S : Type*} [CommRing S] (f : R →+* S) {d : ℕ}
    (D : Matrix (Fin d) (Fin d) R) (x y z : Fin (d + 1)) :
    Tensor.almostAbelian (D.map f) x y z = f (Tensor.almostAbelian D x y z) := by
  cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;> simp

/-- If an integer matrix `D` is a sum of `r` products `u_k w_kᵀ`, and the first flattening of the
bracket of `D` has a triangular `(r + 1) × (r + 1)` submatrix with diagonal entries `±1`, then over
every field the almost-abelian bracket of `D` has border rank `r + 1`. -/
theorem Tensor.borderRank_almostAbelian_int (F : Type*) [Field F] {d r : ℕ}
    (D : Fin d → Fin d → ℤ) (u w : Fin r → Fin d → ℤ)
    (hD : ∀ i j, D i j = ∑ k, u k i * w k j) (s : Fin (r + 1) → Fin (d + 1))
    (g : Fin (r + 1) → Fin (d + 1) × Fin (d + 1))
    (hdiag : ∀ t, Tensor.almostAbelian (Matrix.of D) (s t) (g t).1 (g t).2 = 1 ∨
      Tensor.almostAbelian (Matrix.of D) (s t) (g t).1 (g t).2 = -1)
    (hlow : ∀ t t', t' < t → Tensor.almostAbelian (Matrix.of D) (s t) (g t').1 (g t').2 = 0) :
    borderRank (Tensor.almostAbelian ((Matrix.of D).map (Int.castRingHom F))) = r + 1 := by
  apply le_antisymm
  · refine Tensor.borderRank_almostAbelian_le _ (fun k i => (u k i : F)) (fun k j => (w k j : F))
      fun i j => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, hD, Int.castRingHom, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_sum, Int.cast_mul]
  · refine le_borderRank_of_triangular_first _ s g (fun t => ?_) (fun t t' h => ?_)
    · rw [Tensor.almostAbelian_map]
      rcases hdiag t with h | h <;> simp [h]
    · rw [Tensor.almostAbelian_map, hlow t t' h, map_zero]

end OpenTanuki
