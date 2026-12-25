import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.PartialTransformationMonoidAlgebras

/-! Over every field `F`, multiplication in the algebra `F[PT_n]` of the monoid of all partial
transformations of `{1, …, n}` has tensor rank at least `(n + 1) ^ n`. The algebra is unital of
dimension `(n + 1) ^ n`, so every element is the product of the identity with itself, and the values
of multiplication span the whole algebra. -/

namespace PartialTransformationMonoidAlgebras.R008086

open OpenTanuki Catalogue Module

/-- `PartialTransformationMonoidAlgebras n false S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (PartialTransformationMonoidAlgebras n false S) :=
  Module.Free.of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n false S)

/-- `PartialTransformationMonoidAlgebras n false S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (PartialTransformationMonoidAlgebras n false S) :=
  Module.Finite.of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n false S)

/-- Over every field `F`, multiplication in the algebra `F[PT_n]` of the monoid of all partial
transformations of `{1, …, n}` has tensor rank at least `(n + 1) ^ n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    (n + 1) ^ n ≤ bilinearRank (partialTransformationMonoidMultiplication n false F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.PartialTransformationMonoidAlgebras.isUnital n false F)
  rw [finrank_eq_of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n false F)] at h
  rw [← Catalogue.PartialTransformationMonoidAlgebras.length_elems_false n]
  exact h

end PartialTransformationMonoidAlgebras.R008086
