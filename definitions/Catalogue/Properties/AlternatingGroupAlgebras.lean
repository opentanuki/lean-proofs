import Catalogue.AlternatingGroupAlgebras
import Catalogue.Properties.AlternatingGroups
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Mathlib.Tactic.IntervalCases

/-! The properties of the group algebras `R[A_n]` of the alternating groups that the record O000545
asserts, for `R[A_n] = AlternatingGroupAlgebras n R` over a commutative ring `R`.

* `R[A_n]` is unital (`isUnital`) and associative (`isAssociative`).
* `R[A_n]` is commutative for `n ≤ 3` (`isCommutative`), and over every nonzero ring it is not
  commutative for `n ≥ 4` (`not_isCommutative`).
* Over a field `F` in which the order `n!/2` of `A_n` is not zero, `F[A_n]` is semisimple, by
  Maschke's theorem (`isSemisimple`), and over every field it is Frobenius (`isFrobenius`). -/

namespace Catalogue.AlternatingGroupAlgebras

open Catalogue.Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring and `n ∈ ℕ`. Then `R[A_n]` is unital. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (AlternatingGroupAlgebras n R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring and `n ∈ ℕ`. Then `R[A_n]` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (AlternatingGroupAlgebras n R) :=
  monoidAlgebra_isAssociative R _

/-- Let `R` be a commutative ring and `n ≤ 3`. Then `R[A_n]` is commutative. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 3) (R : Type*) [CommRing R] :
    IsCommutative (AlternatingGroupAlgebras n R) :=
  monoidAlgebra_isCommutative R _ (AlternatingGroups.isCommutative hn).is_comm.comm

/-- Let `R` be a nonzero commutative ring and `n ≥ 4`. Then `R[A_n]` is not commutative. -/
theorem not_isCommutative {n : ℕ} (hn : 4 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (AlternatingGroupAlgebras n R) := by
  have h := AlternatingGroups.not_isCommutative hn
  have : ∃ g h : AlternatingGroups n, g * h ≠ h * g := by
    by_contra hc
    push Not at hc
    exact h ⟨⟨hc⟩⟩
  obtain ⟨g, k, hgk⟩ := this
  exact monoidAlgebra_not_isCommutative R _ hgk

/-- Let `F` be a field and `n ∈ ℕ`, with the number `n!/2` (rounded down) not zero in `F`. Then
`F[A_n]` is semisimple. For `n ≥ 2`, `n!/2` is the order of `A_n`; for `n ≤ 1` the hypothesis
fails. -/
theorem isSemisimple (n : ℕ) (F : Type*) [Field F] (h : ((n.factorial / 2 : ℕ) : F) ≠ 0) :
    IsSemisimple (AlternatingGroupAlgebras n F) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp at h
  refine monoidAlgebra_isSemisimple F _ ?_
  rwa [← Nat.card_eq_fintype_card, AlternatingGroups.natCard hn]

/-- Let `F` be a field and `n ∈ ℕ`. Then `F[A_n]` is Frobenius. -/
theorem isFrobenius (n : ℕ) (F : Type*) [Field F] :
    IsFrobenius F (AlternatingGroupAlgebras n F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.AlternatingGroupAlgebras
