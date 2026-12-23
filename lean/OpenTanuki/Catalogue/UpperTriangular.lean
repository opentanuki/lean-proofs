import OpenTanuki.Border.Basic

/-! The multiplication tensor of the algebra of upper triangular `n × n` matrices, in the basis of
matrix units `E_ij` with `i ≤ j` ordered by rows. Its coefficient at `(E_ij, E_kl, E_pq)` is one
when `j = k`, `p = i`, and `q = l`, and zero otherwise. A tensor that vanishes outside a set of
positions has rank at most the size of that set, so the tensor rank and the border rank of this
tensor are at most the number of triples `i ≤ j ≤ k`. -/

namespace OpenTanuki

open Finset

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- A tensor that vanishes outside a finite set of positions has tensor rank at most the number
of positions in the set. -/
theorem tensorRank_le_card_of_support {T : Tensor m n k R} (s : Finset (Fin m × Fin n × Fin k))
    (hs : ∀ i j o, (i, j, o) ∉ s → T i j o = 0) : tensorRank T ≤ s.card := by
  classical
  let e := s.equivFin
  let p : Fin s.card → Fin m × Fin n × Fin k := fun t => (e.symm t).1
  refine tensorRank_le (r := s.card)
    ⟨fun t => Pi.single (p t).1 (T (p t).1 (p t).2.1 (p t).2.2), fun t => Pi.single (p t).2.1 1,
      fun t => Pi.single (p t).2.2 1, fun i j o => ?_⟩
  have hsum : ∑ t, Pi.single (M := fun _ => R) (p t).1 (T (p t).1 (p t).2.1 (p t).2.2) i *
      Pi.single (M := fun _ => R) (p t).2.1 1 j * Pi.single (M := fun _ => R) (p t).2.2 1 o =
      ∑ q ∈ s, Pi.single (M := fun _ => R) q.1 (T q.1 q.2.1 q.2.2) i *
        Pi.single (M := fun _ => R) q.2.1 1 j *
        Pi.single (M := fun _ => R) q.2.2 1 o := by
    rw [← Finset.sum_coe_sort s, ← e.symm.sum_comp]
  rw [hsum]
  by_cases hm : (i, j, o) ∈ s
  · rw [Finset.sum_eq_single_of_mem (i, j, o) hm]
    · simp
    · rintro ⟨i', j', o'⟩ _ hne
      by_cases hi : i = i'
      · by_cases hj : j = j'
        · by_cases ho : o = o'
          · exact absurd (by rw [hi, hj, ho]) hne
          · simp [Pi.single_apply, ho]
        · simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, hi]
  · rw [hs i j o hm]
    refine (Finset.sum_eq_zero fun q hq => ?_).symm
    obtain ⟨i', j', o'⟩ := q
    by_cases hi : i = i'
    · by_cases hj : j = j'
      · by_cases ho : o = o'
        · subst hi hj ho
          exact absurd hq hm
        · simp [Pi.single_apply, ho]
      · simp [Pi.single_apply, hj]
    · simp [Pi.single_apply, hi]

/-- The positions `(i, j)` with `i ≤ j` of an `n × n` matrix, ordered by rows. -/
def upperPositions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i ≤ j).map fun j => (i, j)

/-- The number of positions on and above the diagonal of an `n × n` matrix. -/
abbrev upperDim (n : ℕ) : ℕ := (upperPositions n).length

/-- The position of the basis element with index `x`. -/
def upperPos (n : ℕ) (x : Fin (upperDim n)) : Fin n × Fin n := (upperPositions n).get x

/-- The multiplication tensor of the algebra of upper triangular `n × n` matrices in the basis
of matrix units `E_ij`, `i ≤ j`, ordered by rows: `E_ij E_kl = E_il` when `j = k`, and `0`
otherwise. -/
def Tensor.upperTriMul (n : ℕ) : Tensor (upperDim n) (upperDim n) (upperDim n) R :=
  fun x y z => if (upperPos n x).2 = (upperPos n y).1 ∧ (upperPos n z).1 = (upperPos n x).1 ∧
    (upperPos n z).2 = (upperPos n y).2 then 1 else 0

/-- The number of nonzero coefficients of the upper triangular multiplication tensor. -/
def upperTriMulCount (n : ℕ) : ℕ :=
  (univ.filter fun q : Fin (upperDim n) × Fin (upperDim n) × Fin (upperDim n) =>
    (upperPos n q.1).2 = (upperPos n q.2.1).1 ∧ (upperPos n q.2.2).1 = (upperPos n q.1).1 ∧
      (upperPos n q.2.2).2 = (upperPos n q.2.1).2).card

/-- Over every commutative ring, the tensor rank of upper triangular matrix multiplication is at
most the number of its nonzero coefficients. -/
theorem tensorRank_upperTriMul_le (n : ℕ) :
    tensorRank (Tensor.upperTriMul n : Tensor _ _ _ R) ≤ upperTriMulCount n := by
  classical
  refine tensorRank_le_card_of_support _ fun x y z hq => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  simp only [Tensor.upperTriMul, ite_eq_right_iff]
  exact fun h => absurd h hq

/-- Over every field, the border rank of upper triangular matrix multiplication is at most the
number of its nonzero coefficients. -/
theorem borderRank_upperTriMul_le {F : Type*} [Field F] (n : ℕ) :
    borderRank (Tensor.upperTriMul n : Tensor _ _ _ F) ≤ upperTriMulCount n :=
  (borderRank_le_tensorRank _).trans (tensorRank_upperTriMul_le n)

end OpenTanuki
