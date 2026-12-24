import Catalogue.FiniteAbelianGroups
import Catalogue.Properties.CyclicGroups
import OpenTanuki.GroupTheory.FGAbelian

/-! The properties of the finite abelian groups `C_{d_1} × ⋯ × C_{d_k}` that the record O000702
asserts: the group has order `d_1 ⋯ d_k` (`natCard`), is abelian, nilpotent, solvable, and
supersolvable, is cyclic when `k ≤ 1` and not cyclic when `k ≥ 2`, is a `p`-group when every `d_i`
divides a power of `p` (for invariant factors, when `d_k` is a power of `p`), is simple when `k = 1`
and `d_1` is a prime, and is perfect exactly when `k = 0`. The invariant-factor conditions
`2 ≤ d_i` and `d_i ∣ d_j` for `i ≤ j` are the framework's `IsInvariantFactors d`, assumed only where
a statement needs them. -/

namespace Catalogue.FiniteAbelianGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies OpenTanuki.GroupTheory

variable (k : ℕ) (d : Fin k → ℕ) [∀ i, NeZero (d i)]

/-- Let `d_1, …, d_k ≥ 1`. Then `C_{d_1} × ⋯ × C_{d_k}` has order `d_1 ⋯ d_k`. -/
theorem natCard : Nat.card (FiniteAbelianGroups k d) = ∏ i, d i := by
  simp [FiniteAbelianGroups, Nat.card_eq_fintype_card]

/-- Let `d_1, …, d_k ≥ 1`. Then `C_{d_1} × ⋯ × C_{d_k}` is abelian. -/
theorem isCommutative : IsCommutative (FiniteAbelianGroups k d) :=
  isCommutative_of_comm mul_comm

/-- Let `k ≤ 1` and `d_1, …, d_k ≥ 1`. Then `C_{d_1} × ⋯ × C_{d_k}` is cyclic: it is trivial for
`k = 0` and the cyclic group `C_{d_1}` for `k = 1`. -/
theorem isCyclicGroup (hk : k ≤ 1) : IsCyclicGroup (FiniteAbelianGroups k d) := by
  interval_cases k
  · exact isCyclic_of_subsingleton
  · have := CyclicGroups.isCyclicGroup (d 0)
    exact ((AddEquiv.piUnique fun i => Fin (d i)).toMultiplicative.isCyclic).2 this

/-- Let `k ≥ 2` and let `d_1, …, d_k` be invariant factors. Then `C_{d_1} × ⋯ × C_{d_k}` is not cyclic,
since `x^{d_k} = 1` for every element `x` while the order `d_1 ⋯ d_k` is larger than `d_k`. -/
theorem not_isCyclicGroup (hk : 2 ≤ k) (hd : IsInvariantFactors d) :
    ¬ IsCyclicGroup (FiniteAbelianGroups k d) := by
  let last : Fin k := ⟨k - 1, by omega⟩
  have hdiv : ∀ i, Fintype.card (Fin (d i)) ∣ d last := fun i => by
    rw [Fintype.card_fin]; exact hd.2 (Fin.mk_le_mk.2 (by omega) : i ≤ last)
  refine not_isCyclicGroup_of_pow_eq_one (e := d last) (by have := hd.1 last; omega)
    (multiplicative_pow_eq_one (pi_nsmul_eq_zero hdiv)) ?_
  rw [natCard]
  exact lt_prod_of_two_le d hd.1 (j' := ⟨0, by omega⟩) (by simp [last, Fin.ext_iff]; omega)

/-- Let `d_1, …, d_k ≥ 1`. Then `C_{d_1} × ⋯ × C_{d_k}` is nilpotent. -/
theorem isNilpotentGroup : IsNilpotentGroup (FiniteAbelianGroups k d) :=
  isNilpotentGroup_of_comm mul_comm

/-- Let `d_1, …, d_k ≥ 1`. Then `C_{d_1} × ⋯ × C_{d_k}` is solvable. -/
theorem isSolvableGroup : IsSolvableGroup (FiniteAbelianGroups k d) :=
  isSolvableGroup_of_comm mul_comm

/-- Let `d_1, …, d_k ≥ 1`. Then `C_{d_1} × ⋯ × C_{d_k}` is supersolvable. -/
theorem isSupersolvableGroup : IsSupersolvableGroup (FiniteAbelianGroups k d) :=
  isSupersolvableGroup_of_comm_of_fintype mul_comm

/-- Let `p, m` be natural numbers and let `d_1, …, d_k ≥ 1` all divide `p^m`. Then
`C_{d_1} × ⋯ × C_{d_k}` is a `p`-group, since `x^{p^m} = 1` for every element `x`. -/
theorem isPGroup (p m : ℕ) (hd : ∀ i, d i ∣ p ^ m) : IsPGroup p (FiniteAbelianGroups k d) :=
  fun x => ⟨m, multiplicative_pow_eq_one
    (pi_nsmul_eq_zero fun i => by rw [Fintype.card_fin]; exact hd i) x⟩

/-- Let `k ≥ 1`, let `d_1, …, d_k` be invariant factors, and let `d_k = p^m`. Then
`C_{d_1} × ⋯ × C_{d_k}` is a `p`-group. -/
theorem isPGroup_of_isInvariantFactors (p m : ℕ) (hk : 1 ≤ k) (hd : IsInvariantFactors d)
    (hlast : d ⟨k - 1, by omega⟩ = p ^ m) : IsPGroup p (FiniteAbelianGroups k d) :=
  isPGroup k d p m fun i => hlast ▸ hd.2 (Fin.mk_le_mk.2 (by omega))

/-- Let `d_1` be a prime. Then the group `C_{d_1}` with one factor is simple. -/
theorem isSimpleGroup (d : Fin 1 → ℕ) [∀ i, NeZero (d i)] (hd : (d 0).Prime) :
    IsSimpleGroup (FiniteAbelianGroups 1 d) :=
  have : Fact (d 0).Prime := ⟨hd⟩
  isSimpleGroup_of_prime_card (p := d 0) (by rw [natCard, Fin.prod_univ_one])

/-- The group with no factors, `k = 0`, is trivial, hence perfect. -/
theorem isPerfectGroup_zero (d : Fin 0 → ℕ) [∀ i, NeZero (d i)] :
    IsPerfectGroup (FiniteAbelianGroups 0 d) :=
  isPerfectGroup_of_subsingleton

/-- Let `k ≥ 1` and `d_1, …, d_k ≥ 2`. Then `C_{d_1} × ⋯ × C_{d_k}` is not perfect. -/
theorem not_isPerfectGroup (hk : 1 ≤ k) (hd : ∀ i, 2 ≤ d i) :
    ¬ IsPerfectGroup (FiniteAbelianGroups k d) := by
  have : Nontrivial (FiniteAbelianGroups k d) := by
    rw [← Finite.one_lt_card_iff_nontrivial, natCard]
    calc 1 < d ⟨0, by omega⟩ := by have := hd ⟨0, by omega⟩; omega
      _ ≤ ∏ i, d i := Finset.single_le_prod (fun i _ => (hd i).trans' one_le_two)
          (Finset.mem_univ _)
  exact not_isPerfectGroup_of_comm mul_comm

end Catalogue.FiniteAbelianGroups
