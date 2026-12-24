import Catalogue.Semilattices
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the semilattices `(S, ∧)` that the record O000646 asserts: associativity,
commutativity, and idempotence of the meet (`isAssociative`, `isCommutative`, `isIdempotent`),
and a two-sided identity when `S` has a greatest element (`isUnital`). -/

namespace Catalogue.Semilattices

open Properties

variable (S : Type*) [SemilatticeInf S] [Finite S]

/-- The semilattice `(S, ∧)` is associative: both bracketings of `x ∧ y ∧ z` are the greatest
lower bound of the three elements. -/
theorem isAssociative : IsAssociative (Semilattices S) :=
  isAssociative_iff.2 fun x y z => congrArg mk (inf_assoc (val x) (val y) (val z))

/-- The semilattice `(S, ∧)` is commutative. -/
theorem isCommutative : IsCommutative (Semilattices S) :=
  isCommutative_iff.2 fun x y => congrArg mk (inf_comm (val x) (val y))

/-- The semilattice `(S, ∧)` is idempotent: `x ∧ x = x`. -/
theorem isIdempotent : IsIdempotent (Semilattices S) :=
  fun x => congrArg mk (inf_idem (val x))

/-- If `S` has a greatest element `t`, the semilattice `(S, ∧)` is unital, with identity `t`:
`t ∧ x = x` for every `x`. -/
theorem isUnital {S : Type*} [SemilatticeInf S] [Finite S] (t : S) (ht : ∀ x : S, x ≤ t) :
    Properties.IsUnital (Semilattices S) :=
  isUnital_of_one (mk t) fun x =>
    ⟨congrArg mk (inf_eq_right.2 (ht (val x))), congrArg mk (inf_eq_left.2 (ht (val x)))⟩

end Catalogue.Semilattices
