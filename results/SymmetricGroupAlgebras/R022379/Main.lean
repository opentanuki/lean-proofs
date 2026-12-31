import Catalogue.SymmetricGroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Combinatorics.Enumerative.Composition

namespace SymmetricGroupAlgebras.R022379
open OpenTanuki Catalogue

/-! Over every field the group algebra of S_n needs at least 2 n! - k(S_n) products (Alder-Strassen over the algebraic closure), and k(S_n) ≤ p(n) ≤ 2^(n-1): the classes of S_n are indexed by cycle types, and sorting the parts embeds the partitions of n into the 2^(n-1) compositions of n. -/

/-- Sorting the parts of a partition gives a composition. -/
def toComp {n : ℕ} (p : Nat.Partition n) : Composition n where
  blocks := Multiset.sort p.parts
  blocks_pos hi := p.parts_pos (by simpa using hi)
  blocks_sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]; exact p.parts_sum

/-- There are at most `2^(n-1)` partitions of `n`. -/
theorem card_partition_le (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ (n - 1) := by
  rw [← composition_card]
  refine Fintype.card_le_of_injective toComp fun p q h => ?_
  have hb : Multiset.sort p.parts = Multiset.sort q.parts :=
    congrArg Composition.blocks h
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq (s := p.parts) (r := fun a b => a ≤ b),
    ← Multiset.sort_eq (s := q.parts) (r := fun a b => a ≤ b), hb]

/-- The symmetric group `S_n` has at most as many conjugacy classes as `n` has partitions. -/
theorem card_conjClasses_perm_le (n : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin n))) ≤ Fintype.card (Nat.Partition n) := by
  classical
  let f : ConjClasses (Equiv.Perm (Fin n)) → (Fintype.card (Fin n)).Partition :=
    Quotient.lift (fun σ => σ.partition) (fun _ _ h => Equiv.Perm.partition_eq_of_isConj.mp h)
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨τ, rfl⟩ := ConjClasses.mk_surjective b
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr hab)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := Nat.Partition _)] at h
  simpa only [Fintype.card_fin] using h

/-- The value `2 n! - 2^(n-1)` is at most `2 |S_n| - k(S_n)`. -/
theorem value_le (n : ℕ) (r : ℕ)
    (hb : 2 * Nat.card (Equiv.Perm (Fin n)) - Nat.card (ConjClasses (Equiv.Perm (Fin n))) ≤ r) :
    (((2 : ℚ) * ((Nat.factorial n : ℕ) : ℚ)) - ((2 : ℚ) ^ (n - 1))) ≤ (r : ℚ) := by
  have hk1 : Nat.card (ConjClasses (Equiv.Perm (Fin n))) ≤ Nat.card (Equiv.Perm (Fin n)) :=
    Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective
  have hk2 := (card_conjClasses_perm_le n).trans (card_partition_le n)
  have hc : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hc] at hb hk1
  have hb' : ((2 * n.factorial - Nat.card (ConjClasses (Equiv.Perm (Fin n))) : ℕ) : ℚ) ≤
      (r : ℚ) := by
    exact_mod_cast hb
  rw [Nat.cast_sub (by omega)] at hb'
  push_cast at hb'
  have hk2' : (Nat.card (ConjClasses (Equiv.Perm (Fin n))) : ℚ) ≤ (2 : ℚ) ^ (n - 1) := by
    exact_mod_cast hk2
  linarith

theorem main (n : ℕ) (R : Type) [Field R] :
    (((2 : ℚ) * ((Nat.factorial n : ℕ) : ℚ)) - ((2 : ℚ) ^ (n - 1))) ≤ ((OpenTanuki.bilinearRank (Catalogue.symmetricGroupAlgebraMultiplication n R) : ℕ) : ℚ) := by
  refine value_le n _ ?_
  exact (two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R (Equiv.Perm (Fin n))).trans
    (quadraticComplexity_bilinearPolynomials_le_bilinearRank _)

end SymmetricGroupAlgebras.R022379