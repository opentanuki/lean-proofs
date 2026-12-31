import Catalogue.SchurAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Catalogue.ZeroSchurAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Data.List.Nodup

namespace SchurAlgebras.R022874
open OpenTanuki Catalogue

/-! The basis `ξ_A` of `S(2, r)` is indexed by the `2 × 2` matrices of nonnegative integers with
entry sum `r`. The coefficient of `ξ_C` in `ξ_A ξ_B` counts words `s` with `(p, s)` in the orbit
`A` and `(s, q)` in the orbit `B`; the column sums of `A` and the row sums of `B` both count the
letters of `s`, so `ξ_A ξ_B = 0` unless they agree. For column sums `(t, r - t)` there are
`(t + 1)(r - t + 1)` matrices `A`, and as many `B` with row sums `(t, r - t)`, so one product for
each such pair gives the rank bound `∑_t (t + 1)^2 (r - t + 1)^2`. -/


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

theorem orbitMatrix_two (p s : List ℕ) :
    SchurAlgebras.orbitMatrix 2 p s =
      [((List.zip p s).filter fun x => x.1 == 0 && x.2 == 0).length,
       ((List.zip p s).filter fun x => x.1 == 0 && x.2 == 1).length,
       ((List.zip p s).filter fun x => x.1 == 1 && x.2 == 0).length,
       ((List.zip p s).filter fun x => x.1 == 1 && x.2 == 1).length] := by
  simp [SchurAlgebras.orbitMatrix, List.range_succ]

/-- Splitting a count by a binary first letter. -/
theorem count_split (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, x.1 < 2) (b : ℕ) :
    (l.filter fun x => x.1 == 0 && x.2 == b).length + (l.filter fun x => x.1 == 1 && x.2 == b).length =
      (l.filter fun x => x.2 == b).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x (List.mem_cons_self ..)
    have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]
    by_cases h2 : x.2 = b
    · rcases (by omega : x.1 = 0 ∨ x.1 = 1) with h1 | h1 <;> simp [h1, h2] <;> omega
    · simp [h2]; omega

theorem count_split' (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, x.2 < 2) (a : ℕ) :
    (l.filter fun x => x.1 == a && x.2 == 0).length + (l.filter fun x => x.1 == a && x.2 == 1).length =
      (l.filter fun x => x.1 == a).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x (List.mem_cons_self ..)
    have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]
    by_cases h1 : x.1 = a
    · rcases (by omega : x.2 = 0 ∨ x.2 = 1) with h2 | h2 <;> simp [h1, h2] <;> omega
    · simp [h1]; omega

theorem snd_count (p s : List ℕ) (h : s.length ≤ p.length) (b : ℕ) :
    ((List.zip p s).filter fun x => x.2 == b).length = (s.filter fun y => y == b).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  conv_rhs => rw [← List.map_snd_zip h]
  rw [List.countP_map]
  rfl

theorem fst_count (s q : List ℕ) (h : s.length ≤ q.length) (a : ℕ) :
    ((List.zip s q).filter fun x => x.1 == a).length = (s.filter fun y => y == a).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  conv_rhs => rw [← List.map_fst_zip h]
  rw [List.countP_map]
  rfl

theorem colSums_orbit (p s : List ℕ) (hp : ∀ x ∈ p, x < 2) (h : s.length ≤ p.length) :
    ZeroSchurAlgebras.colSums 2 (SchurAlgebras.orbitMatrix 2 p s) =
      [(s.filter fun y => y == 0).length, (s.filter fun y => y == 1).length] := by
  have hz : ∀ x ∈ List.zip p s, x.1 < 2 := fun x hx => hp _ (List.of_mem_zip hx).1
  rw [orbitMatrix_two, colSums_four, ← snd_count p s h 0, ← snd_count p s h 1,
    ← count_split _ hz 0, ← count_split _ hz 1]

theorem rowSums_orbit (s q : List ℕ) (hq : ∀ x ∈ q, x < 2) (h : s.length ≤ q.length) :
    ZeroSchurAlgebras.rowSums 2 (SchurAlgebras.orbitMatrix 2 s q) =
      [(s.filter fun y => y == 0).length, (s.filter fun y => y == 1).length] := by
  have hz : ∀ x ∈ List.zip s q, x.2 < 2 := fun x hx => hq _ (List.of_mem_zip hx).2
  rw [orbitMatrix_two, rowSums_four, ← fst_count s q h 0, ← fst_count s q h 1,
    ← count_split' _ hz 0, ← count_split' _ hz 1]


theorem rep_spec (c0 c1 c2 c3 : ℕ) :
    (SchurAlgebras.representative 2 [c0, c1, c2, c3]).1.length = c0 + c1 + c2 + c3 ∧
      (SchurAlgebras.representative 2 [c0, c1, c2, c3]).2.length = c0 + c1 + c2 + c3 ∧
      (∀ x ∈ (SchurAlgebras.representative 2 [c0, c1, c2, c3]).1, x < 2) ∧
      (∀ x ∈ (SchurAlgebras.representative 2 [c0, c1, c2, c3]).2, x < 2) := by
  have e : SchurAlgebras.representative 2 [c0, c1, c2, c3] =
      ((List.replicate c0 (0, 0) ++ List.replicate c1 (0, 1) ++ List.replicate c2 (1, 0) ++
          List.replicate c3 (1, 1)).map Prod.fst,
        (List.replicate c0 (0, 0) ++ List.replicate c1 (0, 1) ++ List.replicate c2 (1, 0) ++
          List.replicate c3 (1, 1)).map Prod.snd) := by
    simp [SchurAlgebras.representative, List.range_succ]
  have hps : ∀ y ∈ List.replicate c0 (0, 0) ++ List.replicate c1 (0, 1) ++
      List.replicate c2 (1, 0) ++ List.replicate c3 ((1 : ℕ), (1 : ℕ)), y.1 < 2 ∧ y.2 < 2 := by
    intro y hy
    simp only [List.mem_append, List.mem_replicate] at hy
    rcases hy with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> decide
  rw [e]
  refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hps y hy).1
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hps y hy).2

theorem sc_eq_zero (r : ℕ) (a b c : Fin (SchurAlgebras.matrices 2 r).length)
    (h : ZeroSchurAlgebras.colSums 2 (M r a) ≠ ZeroSchurAlgebras.rowSums 2 (M r b)) :
    SchurAlgebras.structureConstant 2 r a b c = 0 := by
  obtain ⟨c0, c1, c2, c3, he, hs⟩ := M_spec r c
  obtain ⟨hl1, hl2, hp, hq⟩ := rep_spec c0 c1 c2 c3
  unfold SchurAlgebras.structureConstant
  simp only
  rw [show (SchurAlgebras.matrices 2 r).getD c [] = [c0, c1, c2, c3] from he]
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro s hs' hcond
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨h1, h2⟩ := hcond
  have hsl : s.length = r := ((mem_words.mp hs').1)
  apply h
  change ZeroSchurAlgebras.colSums 2 ((SchurAlgebras.matrices 2 r).getD a []) =
    ZeroSchurAlgebras.rowSums 2 ((SchurAlgebras.matrices 2 r).getD b [])
  rw [← h1, ← h2, colSums_orbit _ _ hp (by omega), rowSums_orbit _ _ hq (by omega)]

theorem schur_rank_le (r : ℕ) (F : Type*) [Field F] :
    ((OpenTanuki.bilinearRank (Catalogue.schurAlgebraMultiplication 2 r F) : ℕ) : ℚ) ≤
      ∑ a ∈ Finset.Icc 0 r, ((((a : ℚ) + (1 : ℚ)) ^ 2) * ((((r : ℚ) - (a : ℚ)) + (1 : ℚ)) ^ 2)) := by
  classical
  have h := tensorRank_le_card_support_pairs (SchurAlgebras.tensor 2 r F)
    (Finset.univ.filter fun p : Fin (SchurAlgebras.matrices 2 r).length ×
        Fin (SchurAlgebras.matrices 2 r).length =>
      ZeroSchurAlgebras.colSums 2 (M r p.1) = ZeroSchurAlgebras.rowSums 2 (M r p.2))
    (fun a b hab c => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [SchurAlgebras.tensor, sc_eq_zero r a b c hab, Nat.cast_zero])
  change ((algebraRank F (SchurAlgebras 2 r F) : ℕ) : ℚ) ≤ _
  rw [OpenTanuki.Phase1.algebraRank_structAlg, ← cast_value r]
  exact_mod_cast h.trans (card_S r)

theorem main (r : ℕ) (F : Type) [Field F] :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.schurAlgebraMultiplication 2 r F)) : ℕ) : ℚ) ≤ (∑ a ∈ Finset.Icc 0 r, ((((a : ℚ) + (1 : ℚ)) ^ 2) * ((((r : ℚ) - (a : ℚ)) + (1 : ℚ)) ^ 2))) := by
  have h := schur_rank_le r F
  have h2 := quadraticComplexity_bilinearPolynomials_le_bilinearRank (schurAlgebraMultiplication 2 r F)
  exact le_trans (by exact_mod_cast h2) h

end SchurAlgebras.R022874