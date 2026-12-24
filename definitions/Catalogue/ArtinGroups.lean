import Mathlib.GroupTheory.Coxeter.Matrix
import Mathlib.GroupTheory.PresentedGroup

/-! The Artin groups: O000879 (Artin groups).

For a Coxeter matrix `M` on a type `B`, in Mathlib's convention with `M i j = 0` for an infinite
entry, the Artin group `A_M` is the group with generators `σ_i` and the braid relations
`σ_i σ_j σ_i ⋯ = σ_j σ_i σ_j ⋯`, both sides with `M i j` factors, for `i ≠ j` with `M i j ≠ 0`. -/

namespace Catalogue

/-- The alternating product `a b a ⋯` with `k` factors. -/
def LieGroups.alternatingProduct {G : Type*} [Monoid G] (a b : G) : ℕ → G
  | 0 => 1
  | k + 1 => a * LieGroups.alternatingProduct b a k

/-- The braid relations of a Coxeter matrix `M`, as elements of the free group on the index type:
`prod(σ_i, σ_j; M i j) prod(σ_j, σ_i; M i j)⁻¹` for `i ≠ j` with `M i j ≠ 0`. -/
def ArtinGroups.relations {B : Type*} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ i j, i ≠ j ∧ M.M i j ≠ 0 ∧ r = LieGroups.alternatingProduct (FreeGroup.of i)
    (FreeGroup.of j) (M.M i j) * (LieGroups.alternatingProduct (FreeGroup.of j) (FreeGroup.of i)
      (M.M i j))⁻¹}

/-- The Artin group of a Coxeter matrix `M`, the group with generators `σ_i` for the indices `i` and
the braid relations of `M`. -/
abbrev ArtinGroups {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedGroup (ArtinGroups.relations M)

end Catalogue
