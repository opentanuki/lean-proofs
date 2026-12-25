import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.BandMatrixMultiplication
import Catalogue.Maps.BandMatrixVectorProduct

/-! The number of positions of a band. An `n × n` matrix with lower bandwidth `p` and upper
bandwidth `q`, both at most `n - 1`, has `n (p + q + 1) - p (p + 1) / 2 - q (q + 1) / 2` positions
`(i, j)` with `i - p ≤ j ≤ i + q`. The positions outside the band are those with `i > j + p` and
those with `j > i + q`, two disjoint triangles: the first is in bijection with the pairs `a < b` of
`Fin (n - p)` by `(i, j) ↦ (j, i - p)`, so it has `(n - p)(n - p - 1)/2` elements, and the second
likewise has `(n - q)(n - q - 1)/2`.

The band matrix-vector product and band matrix multiplication have tensor rank at least the number
of positions of the band of their first factor: each entry `x_ij` of the band is the only entry
that meets `y_j`, or the diagonal entry `y_jj` of the second factor, in the output position
`(i, j)`. -/

namespace OpenTanuki.Phase1

open Finset Catalogue

/-- The positions `(i, j)` of an `n × n` matrix with `i > j + p` are in bijection with the pairs
`a < b` of `Fin (n - p)`. -/
theorem card_below_band (n p : ℕ) :
    (univ.filter fun x : Fin n × Fin n => (x.2 : ℕ) + p < x.1).card = (n - p) * (n - p - 1) / 2 := by
  rw [← card_lt_pairs (n - p)]
  refine Finset.card_bij (fun x hx => (⟨x.2, by
      have := (Finset.mem_filter.mp hx).2; have := x.1.isLt; omega⟩,
      ⟨x.1 - p, by have := (Finset.mem_filter.mp hx).2; have := x.1.isLt; omega⟩))
    (fun x hx => ?_) (fun x hx y hy e => ?_) (fun y hy => ?_)
  · have := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  · have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext e.1)
  · have h := (Finset.mem_filter.mp hy).2
    rw [Fin.lt_def] at h
    refine ⟨(⟨y.2 + p, by have := y.2.isLt; omega⟩, ⟨y.1, by have := y.1.isLt; omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp))

/-- The positions `(i, j)` of an `n × n` matrix with `j > i + q` are in bijection with the pairs
`a < b` of `Fin (n - q)`. -/
theorem card_above_band (n q : ℕ) :
    (univ.filter fun x : Fin n × Fin n => (x.1 : ℕ) + q < x.2).card = (n - q) * (n - q - 1) / 2 := by
  rw [← card_below_band n q]
  exact Finset.card_equiv (Equiv.prodComm _ _) fun x => by simp

/-- An `n × n` band matrix with lower bandwidth `p ≤ n - 1` and upper bandwidth `q ≤ n - 1` has
`n (p + q + 1) - p (p + 1) / 2 - q (q + 1) / 2` positions. -/
theorem length_bandPositions {n p q : ℕ} (hp : p ≤ n - 1) (hq : q ≤ n - 1) :
    (bandPositions n p q).length = n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2 := by
  rw [bandPositions, length_rowMajorPositions]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)))
    (fun x => decide ((x.1 : ℕ) ≤ x.2 + p ∧ (x.2 : ℕ) ≤ x.1 + q) = true)
  have hout : (univ.filter fun x : Fin n × Fin n =>
      ¬decide ((x.1 : ℕ) ≤ x.2 + p ∧ (x.2 : ℕ) ≤ x.1 + q) = true) =
      (univ.filter fun x : Fin n × Fin n => (x.2 : ℕ) + p < x.1) ∪
        (univ.filter fun x : Fin n × Fin n => (x.1 : ℕ) + q < x.2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, decide_eq_true_eq]
    omega
  have hdisj : Disjoint (univ.filter fun x : Fin n × Fin n => (x.2 : ℕ) + p < x.1)
      (univ.filter fun x : Fin n × Fin n => (x.1 : ℕ) + q < x.2) := by
    rw [Finset.disjoint_filter]
    intro x _ h
    omega
  rw [hout, Finset.card_union_of_disjoint hdisj, card_below_band, card_above_band,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
  have e1 : ∀ k : ℕ, k * (k - 1) / 2 * 2 = k * (k - 1) := fun k =>
    Nat.div_mul_cancel (by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (k - 1), by rw [ht]; ring⟩
      · exact ⟨k * t, by rw [ht]; simp; ring⟩)
  have e2 : ∀ k : ℕ, k * (k + 1) / 2 * 2 = k * (k + 1) := fun k => by
    have := e1 (k + 1)
    simpa [Nat.mul_comm] using this
  have key : ∀ r : ℕ, r ≤ n - 1 →
      (n - r) * (n - r - 1) + 2 * (n * r) + n = n * n + r * (r + 1) := by
    intro r hr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.zero_sub, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      have : r = 0 := by omega
      simp [this]
    · obtain ⟨k, rfl⟩ : ∃ k, n = r + k + 1 := ⟨n - r - 1, by omega⟩
      rw [show r + k + 1 - r = k + 1 by omega, show k + 1 - 1 = k by omega]
      ring
  have h1 := e1 (n - p)
  have h2 := e1 (n - q)
  have h3 := e2 p
  have h4 := e2 q
  have k1 := key p hp
  have k2 := key q hq
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

section Rank

variable {F : Type*} [Field F]

/-- Over every field, the band matrix-vector product with bandwidths `p` and `q` has tensor rank at
least the number of positions of the band. -/
theorem length_le_bilinearRank_bandMatrixVectorProduct (n p q : ℕ) :
    (bandPositions n p q).length ≤ bilinearRank (bandMatrixVectorProduct F n p q) := by
  refine le_bilinearRank_tensorBilin_first _
    (fun a => (((bandPositions n p q).get a).2, ((bandPositions n p q).get a).1)) (fun _ => 0)
    (fun a => by simp [sparseMatVecTensor]) fun a a' hne hz => absurd ?_ hne
  simp only [sparseMatVecTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  exact (nodup_rowMajorPositions _).get_inj_iff.mp (hz.trans Prod.mk.eta)

/-- Over every nonzero commutative ring, the band matrix-vector product with bandwidths `p` and
`q` has tensor rank at most the number of positions of the band: each entry of the band meets one
coordinate of the vector. -/
theorem bilinearRank_bandMatrixVectorProduct_le {R : Type*} [CommRing R] [StrongRankCondition R]
    (n p q : ℕ) :
    bilinearRank (bandMatrixVectorProduct R n p q) ≤ (bandPositions n p q).length := by
  rw [bandMatrixVectorProduct, sparseMatrixVectorProduct, bilinearRank_tensorBilin]
  refine (tensorRank_le_card_of_support _ (fun a => (a, ((bandPositions n p q).get a).2))
    fun a b o h => ⟨a, ?_⟩).trans_eq (Fintype.card_fin _)
  simp only [sparseMatVecTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  rw [h]

/-- Over every field, band matrix multiplication has tensor rank at least the number of positions
of the band of the first factor, when its bandwidths `p` and `q` are at most `n - 1`. -/
theorem length_le_bilinearRank_bandMatrixMultiplication (n p q r s : ℕ) (hp : p ≤ n - 1)
    (hq : q ≤ n - 1) :
    (bandPositions n p q).length ≤ bilinearRank (bandMatrixMultiplication F n p q r s) := by
  let pP := fun x : Fin n × Fin n => decide ((x.1 : ℕ) ≤ x.2 + p ∧ (x.2 : ℕ) ≤ x.1 + q)
  let pQ := fun x : Fin n × Fin n => decide ((x.1 : ℕ) ≤ x.2 + r ∧ (x.2 : ℕ) ≤ x.1 + s)
  let pO := fun x : Fin n × Fin n => decide ((x.1 : ℕ) ≤ x.2 + min (p + r) (n - 1) ∧
    (x.2 : ℕ) ≤ x.1 + min (q + s) (n - 1))
  have cm : ∀ (ij : Fin n × Fin n) (a b : Fin n),
      Structured.coordMatrix F 0 ij a b = if a = ij.1 ∧ b = ij.2 then 1 else 0 := by
    intro ij a b
    simp only [Structured.coordMatrix, Int.cast_zero, ite_self]
  have prod : ∀ (x y : Fin n × Fin n) (a : Fin n),
      (Structured.coordMatrix F 0 x * Structured.coordMatrix F 0 (y.2, y.2)) a y.2 =
        Structured.coordMatrix F 0 x a y.2 := by
    intro x y a
    rw [Matrix.mul_apply, Finset.sum_eq_single y.2]
    · simp [cm]
    · intro m _ hm
      simp [cm, hm]
    · simp
  have hmem : ∀ k : Fin (bandPositions n p q).length, pP (bandPositions n p q)[k] = true :=
    fun k => (mem_rowMajorPositions pP _).mp (List.getElem_mem _)
  have gQ : ∀ y (h : pQ y = true), (bandPositions n r s)[(Fin.cast rfl ((positionEquiv pQ).symm
      ⟨y, h⟩) : Fin (bandPositions n r s).length)] = y :=
    fun y h => get_positionEquiv_symm pQ ⟨y, h⟩
  have gO : ∀ y (h : pO y = true),
      (bandPositions n (min (p + r) (n - 1)) (min (q + s) (n - 1)))[(Fin.cast rfl
        ((positionEquiv pO).symm ⟨y, h⟩) :
          Fin (bandPositions n (min (p + r) (n - 1)) (min (q + s) (n - 1))).length)] = y :=
    fun y h => get_positionEquiv_symm pO ⟨y, h⟩
  refine le_bilinearRank_tensorBilin_first _ (fun k =>
    (Fin.cast rfl ((positionEquiv pQ).symm ⟨((bandPositions n p q)[k].2,
        (bandPositions n p q)[k].2), by simp [pQ]⟩),
      Fin.cast rfl ((positionEquiv pO).symm ⟨(bandPositions n p q)[k], by
        have := hmem k
        simp only [pP, pO, decide_eq_true_eq] at this ⊢
        omega⟩))) (fun _ => 0) (fun k => ?_) (fun k k' hne hz => ?_)
  · simp only [Structured.productTensor, gQ, gO, prod, cm]
    simp
  · simp only [Structured.productTensor, gQ, gO, prod, cm] at hz
    have e : (bandPositions n p q)[k'] = (bandPositions n p q)[k] := by
      by_contra hc
      apply hz
      rw [ite_eq_right]
      intro h
      exact hc (Prod.ext h.1.symm h.2.symm)
    exact (hne (Fin.ext ((nodup_rowMajorPositions pP).getElem_inj_iff.mp e))).elim

end Rank

end OpenTanuki.Phase1
