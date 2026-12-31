import Catalogue.NortonAlgebrasJohnsonGraphs
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.Families.JordanAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Tensor.Substitution
import Mathlib.Algebra.BigOperators.Field

namespace NortonAlgebrasJohnsonGraphs.R004447
open OpenTanuki Catalogue

/-! The Norton product of the Johnson graph `J(n, 2)` is `f ⋆ g := π(f ∘ g)`, where `f ∘ g` is the
entrywise product of the weightings on the `n(n-1)/2` edges and `π` is a linear projection. Each
edge value `f(e) g(e)` is one product of a linear form in each factor, so the tensor rank is at
most `n(n-1)/2`. -/

open NortonAlgebrasJohnsonGraphs Finset

/-- The row sum `s_a` of a weighting `h` of the edges. -/
def S (n : ℕ) {F : Type*} [Field F] (h : ℕ → ℕ → F) (a : ℕ) : F :=
  ∑ l ∈ range n, if l ≠ a then h (min a l) (max a l) else 0

theorem proj_eq (n : ℕ) {F : Type*} [Field F] (h : ℕ → ℕ → F) (i j : ℕ) :
    proj n h i j = h i j - (S n h i - (∑ a ∈ range n, S n h a) / (2 * n - 2)) / (n - 2) -
      (S n h j - (∑ a ∈ range n, S n h a) / (2 * n - 2)) / (n - 2) := rfl

theorem S_congr (n : ℕ) {F : Type*} [Field F] (h h' : ℕ → ℕ → F)
    (hh : ∀ p q, p < q → q < n → h p q = h' p q) (a : ℕ) (ha : a < n) : S n h a = S n h' a := by
  unfold S
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  split_ifs with hla
  · exact hh _ _ (by omega) (by omega)
  · rfl

/-- The projection reads a weighting only on the edges. -/
theorem proj_congr (n : ℕ) {F : Type*} [Field F] (h h' : ℕ → ℕ → F)
    (hh : ∀ p q, p < q → q < n → h p q = h' p q) (i j : ℕ) (hij : i < j) (hj : j < n) :
    proj n h i j = proj n h' i j := by
  rw [proj_eq, proj_eq, S_congr n h h' hh i (by omega), S_congr n h h' hh j hj,
    sum_congr rfl fun a ha => S_congr n h h' hh a (mem_range.mp ha), hh i j hij hj]

/-- The indicator weighting of the edge `e`. -/
def delta {F : Type*} [Field F] (e : ℕ × ℕ) : ℕ → ℕ → F := fun i j => if (i, j) = e then 1 else 0

theorem S_sum (n : ℕ) {F : Type*} [Field F] (E : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (a : ℕ) :
    S n (fun i j => ∑ e ∈ E, c e * delta e i j) a = ∑ e ∈ E, c e * S n (delta e) a := by
  unfold S
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- The projection is linear. -/
theorem proj_sum (n : ℕ) {F : Type*} [Field F] (E : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (i j : ℕ) :
    proj n (fun i j => ∑ e ∈ E, c e * delta e i j) i j = ∑ e ∈ E, c e * proj n (delta e) i j := by
  simp only [proj_eq, S_sum]
  have key : ∀ e ∈ E, c e * (delta e i j - (S n (delta e) i -
      (∑ a ∈ range n, S n (delta e) a) / (2 * n - 2)) / (n - 2) - (S n (delta e) j -
      (∑ a ∈ range n, S n (delta e) a) / (2 * n - 2)) / (n - 2)) =
      c e * delta e i j - (c e * S n (delta e) i - (∑ a ∈ range n, c e * S n (delta e) a) /
        (2 * n - 2)) / (n - 2) - (c e * S n (delta e) j - (∑ a ∈ range n, c e * S n (delta e) a) /
        (2 * n - 2)) / (n - 2) := by
    intro e _
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_comm (s := range n), sum_congr rfl key, sum_sub_distrib, sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_div, sum_sub_distrib, sum_sub_distrib, ← Finset.sum_div]

open Catalogue.Properties.JordanAlgebras in
/-- The coordinate edges `{p, q}` with `1 ≤ p < q < n` other than `{1, 2}` number `n(n-3)/2`. -/
theorem length_coordEdges (n : ℕ) (hn : 3 ≤ n) : (coordEdges n).length = n * (n - 3) / 2 := by
  have hnd : (coordEdges n).Nodup := (nodup_upperPairs n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have h : (coordEdges n).toFinset =
      (((upperPairs (n - 1)).toFinset.image fun e => (e.1 + 1, e.2 + 1))).erase (1, 2) := by
    ext ⟨p, q⟩
    simp only [coordEdges, List.mem_toFinset, List.mem_filter, mem_upperPairs, Finset.mem_erase,
      Finset.mem_image, decide_eq_true_eq, Prod.mk.injEq, ne_eq, Prod.exists]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h4, p - 1, q - 1, ⟨by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨h4, a, b, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega, h4⟩
  rw [h, Finset.card_erase_of_mem, Finset.card_image_of_injective, List.toFinset_card_of_nodup
    (nodup_upperPairs _)]
  · have := length_upperPairs (n - 1)
    have h2 : n * (n - 3) + 2 = (n - 1) * (n - 1 - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [show k + 3 - 3 = k by omega, show k + 3 - 1 - 1 = k + 1 by omega,
        show k + 3 - 1 = k + 2 by omega]
      ring
    omega
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  · simp only [Finset.mem_image, List.mem_toFinset, Prod.mk.injEq, Prod.exists]
    exact ⟨0, 1, mem_upperPairs.mpr ⟨by omega, by omega⟩, rfl, rfl⟩

open Catalogue.Properties.JordanAlgebras in
/-- The Norton product `π(f ∘ g)` takes one product `f(e) g(e)` for each edge `e`. -/
theorem tensorRank_le (n : ℕ) (hn : 3 ≤ n) (F : Type*) [Field F] [CharZero F] :
    tensorRank (NortonAlgebrasJohnsonGraphs.tensor n F) ≤ n * (n - 1) / 2 := by
  classical
  let E := (upperPairs n).toFinset
  let X : Fin (n * (n - 3) / 2) → ℕ × ℕ → F := fun a e => extend n (Pi.single a (1 : F)) e.1 e.2
  have hE : E.card = n * (n - 1) / 2 := by
    rw [List.toFinset_card_of_nodup (nodup_upperPairs n)]
    have := length_upperPairs n
    omega
  rw [← hE]
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum E (fun e a => X a e) (fun e b => X b e)
    (fun e c => proj n (delta e) ((coordEdges n).getD c (0, 0)).1
      ((coordEdges n).getD c (0, 0)).2) ?_
  funext a b c
  simp only [Finset.sum_apply, Tensor.pure]
  have hc : (coordEdges n).getD c (0, 0) ∈ upperPairs n := by
    rw [List.getD_eq_getElem _ _ (by rw [length_coordEdges n hn]; exact c.isLt)]
    exact (List.mem_filter.mp (List.getElem_mem _)).1
  obtain ⟨hc1, hc2⟩ := lt_of_mem_upperPairs hc
  unfold NortonAlgebrasJohnsonGraphs.tensor
  rw [proj_congr n _ (fun i j => ∑ e ∈ E, (X a e * X b e) * delta e i j) ?_ _ _ hc1 hc2,
    proj_sum]
  intro p q hpq hq
  rw [Finset.sum_eq_single (p, q)]
  · simp [delta, X]
  · intro e _ he
    simp only [delta, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    intro h
    exact absurd h.symm he
  · intro h
    exact absurd (List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨hpq, hq⟩)) h

theorem cast_tri (n : ℕ) (hn : 1 ≤ n) :
    ((n * (n - 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hn]
  push_cast
  ring

theorem main (n : ℕ) [CharZero ℂ] (h_n : 5 ≤ n) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.nortonJohnsonProduct n ℂ) : ℕ) : ℚ) ≤ (((n : ℚ) * ((n : ℚ) - (1 : ℚ))) / (2 : ℚ)) := by
  have h := (borderRank_le_tensorRank _).trans (tensorRank_le n (by omega) ℂ)
  change ((bilinearBorderRank (LinearMap.mul ℂ (NortonAlgebrasJohnsonGraphs n ℂ)) : ℕ) : ℚ) ≤ _
  rw [OpenTanuki.Phase1.bilinearBorderRank_structAlg, ← cast_tri n (by omega)]
  exact_mod_cast h

end NortonAlgebrasJohnsonGraphs.R004447