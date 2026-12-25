import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.FullTransformationMonoidAlgebras

/-! Over every field `F`, multiplication in the full transformation monoid algebra `F[T_n]` has
tensor rank at least `n ^ n`. The algebra is unital of dimension `n ^ n`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace FullTransformationMonoidAlgebras.R008030

open OpenTanuki Catalogue Module

/-- `FullTransformationMonoidAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (FullTransformationMonoidAlgebras n S) :=
  Module.Free.of_basis (Catalogue.FullTransformationMonoidAlgebras.basis n S)

/-- `FullTransformationMonoidAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (FullTransformationMonoidAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.FullTransformationMonoidAlgebras.basis n S)

/-- Over every field `F`, multiplication in the full transformation monoid algebra `F[T_n]` has
tensor rank at least `n ^ n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n ^ n ≤ bilinearRank (fullTransformationMonoidMultiplication n F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.FullTransformationMonoidAlgebras.isUnital n F)
  rw [finrank_eq_of_basis (Catalogue.FullTransformationMonoidAlgebras.basis n F)] at h
  exact h

end FullTransformationMonoidAlgebras.R008030
