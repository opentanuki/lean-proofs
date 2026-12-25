import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FullTransformationMonoidAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the full transformation monoid algebra
`F[T_n]` has tensor rank at most `n ^ (2 n)`: one product for each pair of basis elements of the
algebra, which has dimension `n ^ n`. -/

namespace FullTransformationMonoidAlgebras.R008032

open OpenTanuki Catalogue Module

/-- `FullTransformationMonoidAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (FullTransformationMonoidAlgebras n S) :=
  Module.Free.of_basis (Catalogue.FullTransformationMonoidAlgebras.basis n S)

/-- `FullTransformationMonoidAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (FullTransformationMonoidAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.FullTransformationMonoidAlgebras.basis n S)

/-- Over every field `F`, the commutator `x y - y x` of the full transformation monoid algebra
`F[T_n]` has tensor rank at most `n ^ (2 n)`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (fullTransformationMonoidCommutator n F) ≤ (n ^ n) * (n ^ n) := by
  have h := bilinearRank_le_finrank_mul_finrank (fullTransformationMonoidCommutator n F)
  rw [finrank_eq_of_basis (Catalogue.FullTransformationMonoidAlgebras.basis n F)] at h
  exact h

end FullTransformationMonoidAlgebras.R008032
