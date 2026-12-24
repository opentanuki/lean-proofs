import Catalogue.SemilatticeAlgebras
import Catalogue.InverseSemigroupAlgebras
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Powerset

/-! Checks of the definitions of the semilattices, the inverse semigroups, and their algebras
against the records O000646, O000647, O000648, and O000649, with values computed outside Lean:
meets in the semilattice of subsets of a two-element set under intersection, and the inverse
semigroup property of a two-element semilattice. -/

namespace Catalogue.Tests.SemilatticeAlgebras

open Catalogue Semilattices

/-- Meets of subsets of `{0, 1}`: `{0} ∧ {0, 1} = {0}`, `{0} ∧ {1} = ∅`. -/
example : (mk {0} * mk Finset.univ : Semilattices (Finset (Fin 2))) = mk {0} ∧
    (mk {0} * mk {1} : Semilattices (Finset (Fin 2))) = mk ∅ := by
  decide

/-- The two-element semilattice `Fin 2` under `min`, as a semigroup. -/
instance : Semigroup (Semilattices (Fin 2)) where
  mul_assoc x y z := inf_assoc (a := Semilattices.val x) (b := Semilattices.val y)
    (c := Semilattices.val z)

/-- The two-element semilattice is an inverse semigroup: each element is its own unique inverse. -/
example : IsInverseSemigroup (Semilattices (Fin 2)) := by
  intro x
  refine ⟨x, ?_, fun y hy => ?_⟩
  · revert x
    decide
  · revert x y
    decide

end Catalogue.Tests.SemilatticeAlgebras
