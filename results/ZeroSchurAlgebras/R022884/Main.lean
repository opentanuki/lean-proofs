import Catalogue.ZeroSchurAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Data.List.Nodup

namespace ZeroSchurAlgebras.R022884
open OpenTanuki Catalogue

/-! The basis of `S_0(2, r)` is indexed by the `2 × 2` matrices of nonnegative integers with entry
sum `r`, and `e_A e_B = 0` unless the column sums of `A` equal the row sums of `B`. For column sums
`(t, r - t)` there are `(t + 1)(r - t + 1)` matrices `A`, and as many matrices `B` with row sums
`(t, r - t)`, so one product for each such pair gives the rank bound
`∑_t (t + 1)^2 (r - t + 1)^2`. -/


theorem nodup_words {L : List ℕ} (hL : L.Nodup) (k : ℕ) : (words L k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ih.map (fun u v h => List.cons_injective h), ?_⟩
    refine hL.imp ?_
    intro a b hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, h⟩
    exact hab (List.cons_eq_cons.mp h).1.symm

theorem nodup_matrices (n r : ℕ) : (SchurAlgebras.matrices n r).Nodup :=
  (nodup_words List.nodup_range _).filter _

/-- The matrix with index `a`. -/
def M (r : ℕ) (a : ℕ) : List ℕ := (SchurAlgebras.matrices 2 r).getD a []

theorem M_spec (r : ℕ) (a : Fin (SchurAlgebras.matrices 2 r).length) :
    ∃ a0 a1 a2 a3, M r a = [a0, a1, a2, a3] ∧ a0 + a1 + a2 + a3 = r := by
  have hm : M r a ∈ SchurAlgebras.matrices 2 r := by
    rw [M, List.getD_eq_getElem _ _ a.isLt]
    exact List.getElem_mem _
  simp only [SchurAlgebras.matrices, List.mem_filter, mem_words, beq_iff_eq] at hm
  obtain ⟨⟨hl, -⟩, hs⟩ := hm
  obtain ⟨a0, a1, a2, a3, he⟩ := List.length_eq_four.mp hl
  refine ⟨a0, a1, a2, a3, he, ?_⟩
  rw [he] at hs
  simpa [add_assoc] using hs

theorem M_inj (r : ℕ) : Function.Injective fun a : Fin (SchurAlgebras.matrices 2 r).length => M r a := by
  intro a b h
  simp only [M] at h
  rw [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt] at h
  exact Fin.ext ((nodup_matrices 2 r).getElem_inj_iff.mp h)

theorem colSums_four (a0 a1 a2 a3 : ℕ) :
    ZeroSchurAlgebras.colSums 2 [a0, a1, a2, a3] = [a0 + a2, a1 + a3] := by
  simp [ZeroSchurAlgebras.colSums, List.range_succ]

theorem rowSums_four (a0 a1 a2 a3 : ℕ) :
    ZeroSchurAlgebras.rowSums 2 [a0, a1, a2, a3] = [a0 + a1, a2 + a3] := by
  simp [ZeroSchurAlgebras.rowSums, List.range_succ]

open Finset in
theorem card_A (r t : ℕ) :
    (univ.filter fun a : Fin (SchurAlgebras.matrices 2 r).length =>
      ZeroSchurAlgebras.colSums 2 (M r a) = [t, r - t]).card ≤ (t + 1) * (r - t + 1) := by
  calc _ ≤ ((antidiagonal t ×ˢ antidiagonal (r - t)).image
        (fun uv : (ℕ × ℕ) × (ℕ × ℕ) => [uv.1.1, uv.2.1, uv.1.2, uv.2.2])).card := by
        apply Finset.card_le_card_of_injOn (fun a : Fin (SchurAlgebras.matrices 2 r).length => M r a)
        · intro a ha
          obtain ⟨a0, a1, a2, a3, he, hs⟩ := M_spec r a
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
          rw [he, colSums_four] at ha
          simp only [List.cons.injEq, and_true] at ha
          simp only [coe_image, coe_product, Set.mem_image, Set.mem_prod, mem_coe,
            mem_antidiagonal, Prod.exists]
          exact ⟨a0, a2, a1, a3, ⟨ha.1, ha.2⟩, he.symm⟩
        · exact (M_inj r).injOn
    _ ≤ (antidiagonal t ×ˢ antidiagonal (r - t)).card := card_image_le
    _ = (t + 1) * (r - t + 1) := by
        rw [card_product, Nat.card_antidiagonal, Nat.card_antidiagonal]

open Finset in
theorem card_B (r t : ℕ) :
    (univ.filter fun b : Fin (SchurAlgebras.matrices 2 r).length =>
      ZeroSchurAlgebras.rowSums 2 (M r b) = [t, r - t]).card ≤ (t + 1) * (r - t + 1) := by
  calc _ ≤ ((antidiagonal t ×ˢ antidiagonal (r - t)).image
        (fun uv : (ℕ × ℕ) × (ℕ × ℕ) => [uv.1.1, uv.1.2, uv.2.1, uv.2.2])).card := by
        apply Finset.card_le_card_of_injOn (fun a : Fin (SchurAlgebras.matrices 2 r).length => M r a)
        · intro a ha
          obtain ⟨a0, a1, a2, a3, he, hs⟩ := M_spec r a
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
          rw [he, rowSums_four] at ha
          simp only [List.cons.injEq, and_true] at ha
          simp only [coe_image, coe_product, Set.mem_image, Set.mem_prod, mem_coe,
            mem_antidiagonal, Prod.exists]
          exact ⟨a0, a1, a2, a3, ⟨ha.1, ha.2⟩, he.symm⟩
        · exact (M_inj r).injOn
    _ ≤ (antidiagonal t ×ˢ antidiagonal (r - t)).card := card_image_le
    _ = (t + 1) * (r - t + 1) := by
        rw [card_product, Nat.card_antidiagonal, Nat.card_antidiagonal]

open Finset in
/-- The pairs of basis matrices `(A, B)` with the column sums of `A` equal to the row sums of `B`
number at most `∑_t ((t + 1)(r - t + 1))^2`. -/
theorem card_S (r : ℕ) :
    (univ.filter fun p : Fin (SchurAlgebras.matrices 2 r).length ×
        Fin (SchurAlgebras.matrices 2 r).length =>
      ZeroSchurAlgebras.colSums 2 (M r p.1) = ZeroSchurAlgebras.rowSums 2 (M r p.2)).card ≤
      ∑ t ∈ range (r + 1), ((t + 1) * (r - t + 1)) ^ 2 := by
  classical
  have hsub : (univ.filter fun p : Fin (SchurAlgebras.matrices 2 r).length ×
        Fin (SchurAlgebras.matrices 2 r).length =>
      ZeroSchurAlgebras.colSums 2 (M r p.1) = ZeroSchurAlgebras.rowSums 2 (M r p.2)) ⊆
      (range (r + 1)).biUnion fun t =>
        (univ.filter fun a : Fin (SchurAlgebras.matrices 2 r).length =>
          ZeroSchurAlgebras.colSums 2 (M r a) = [t, r - t]) ×ˢ
        (univ.filter fun b : Fin (SchurAlgebras.matrices 2 r).length =>
          ZeroSchurAlgebras.rowSums 2 (M r b) = [t, r - t]) := by
    rintro ⟨a, b⟩ hab
    simp only [mem_filter, mem_univ, true_and] at hab
    obtain ⟨a0, a1, a2, a3, he, hs⟩ := M_spec r a
    have hc : ZeroSchurAlgebras.colSums 2 (M r a) = [a0 + a2, r - (a0 + a2)] := by
      rw [he, colSums_four]
      congr 2
      omega
    simp only [mem_biUnion, mem_range, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨a0 + a2, by omega, hc, hab ▸ hc⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := by
      refine sum_le_sum fun t ht => ?_
      rw [mem_range] at ht
      rw [card_product, sq]
      exact Nat.mul_le_mul (card_A r t) (card_B r t)

theorem cast_value (r : ℕ) :
    ((∑ t ∈ Finset.range (r + 1), ((t + 1) * (r - t + 1)) ^ 2 : ℕ) : ℚ) =
      ∑ a ∈ Finset.Icc 0 r, ((((a : ℚ) + (1 : ℚ)) ^ 2) * ((((r : ℚ) - (a : ℚ)) + (1 : ℚ)) ^ 2)) := by
  rw [show Finset.Icc 0 r = Finset.range (r + 1) by
    ext a; simp only [Finset.mem_Icc, Finset.mem_range]; omega, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem zeroSchur_rank_le (r : ℕ) (F : Type*) [Field F] :
    ((OpenTanuki.bilinearRank (Catalogue.zeroSchurMultiplication 2 r F) : ℕ) : ℚ) ≤
      ∑ a ∈ Finset.Icc 0 r, ((((a : ℚ) + (1 : ℚ)) ^ 2) * ((((r : ℚ) - (a : ℚ)) + (1 : ℚ)) ^ 2)) := by
  classical
  have h := tensorRank_le_card_support_pairs (ZeroSchurAlgebras.tensor 2 r F)
    (Finset.univ.filter fun p : Fin (SchurAlgebras.matrices 2 r).length ×
        Fin (SchurAlgebras.matrices 2 r).length =>
      ZeroSchurAlgebras.colSums 2 (M r p.1) = ZeroSchurAlgebras.rowSums 2 (M r p.2))
    (fun a b hab c => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [ZeroSchurAlgebras.tensor]
      rw [ite_eq_right_iff]
      rintro ⟨h1, -⟩
      exact absurd h1 hab)
  change ((algebraRank F (ZeroSchurAlgebras 2 r F) : ℕ) : ℚ) ≤ _
  rw [OpenTanuki.Phase1.algebraRank_structAlg, ← cast_value r]
  exact_mod_cast h.trans (card_S r)

theorem main (r : ℕ) (F : Type) [Field F] :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.zeroSchurMultiplication 2 r F)) : ℕ) : ℚ) ≤ (∑ a ∈ Finset.Icc 0 r, ((((a : ℚ) + (1 : ℚ)) ^ 2) * ((((r : ℚ) - (a : ℚ)) + (1 : ℚ)) ^ 2))) := by
  have h := zeroSchur_rank_le r F
  have h2 := quadraticComplexity_bilinearPolynomials_le_bilinearRank (zeroSchurMultiplication 2 r F)
  exact le_trans (by exact_mod_cast h2) h

end ZeroSchurAlgebras.R022884