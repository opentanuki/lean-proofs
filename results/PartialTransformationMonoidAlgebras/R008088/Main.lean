import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PartialTransformationMonoidAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the algebra `F[PT_n]` of the monoid of all
partial transformations of `{1, …, n}` has tensor rank at most `(n + 1) ^ (2 n)`: one product for
each pair of basis elements of the algebra, which has dimension `(n + 1) ^ n`. -/

namespace PartialTransformationMonoidAlgebras.R008088

open OpenTanuki Catalogue Module

/-- `PartialTransformationMonoidAlgebras n false S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (PartialTransformationMonoidAlgebras n false S) :=
  Module.Free.of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n false S)

/-- `PartialTransformationMonoidAlgebras n false S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (PartialTransformationMonoidAlgebras n false S) :=
  Module.Finite.of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n false S)

/-- Over every field `F`, the commutator `x y - y x` of the algebra `F[PT_n]` of the monoid of all
partial transformations of `{1, …, n}` has tensor rank at most `(n + 1) ^ (2 n)`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (partialTransformationMonoidCommutator n false F) ≤
      ((n + 1) ^ n) * ((n + 1) ^ n) := by
  have h := bilinearRank_le_finrank_mul_finrank (partialTransformationMonoidCommutator n false F)
  rw [finrank_eq_of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n false F)] at h
  rw [← Catalogue.PartialTransformationMonoidAlgebras.length_elems_false n]
  exact h

end PartialTransformationMonoidAlgebras.R008088
