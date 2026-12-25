import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.BooleanUnionSemilatticeAlgebras

/-! Over every field `F`, multiplication in the union semilattice algebra `F[2^[n], ∪]` of the
subsets of `{1, …, n}` has tensor rank at least `2 ^ n`. The algebra is unital of dimension `2 ^ n`,
so every element is the product of the identity with itself, and the values of multiplication span
the whole algebra. -/

namespace BooleanUnionSemilatticeAlgebras.R008005

open OpenTanuki Catalogue Module

/-- `BooleanUnionSemilatticeAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (BooleanUnionSemilatticeAlgebras n S) :=
  Module.Free.of_basis (Catalogue.BooleanUnionSemilatticeAlgebras.basis n S)

/-- `BooleanUnionSemilatticeAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (BooleanUnionSemilatticeAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.BooleanUnionSemilatticeAlgebras.basis n S)

/-- Over every field `F`, multiplication in the union semilattice algebra `F[2^[n], ∪]` of the
subsets of `{1, …, n}` has tensor rank at least `2 ^ n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    2 ^ n ≤ bilinearRank (booleanSemilatticeMultiplication n F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.BooleanUnionSemilatticeAlgebras.isUnital n F)
  rw [finrank_eq_of_basis (Catalogue.BooleanUnionSemilatticeAlgebras.basis n F)] at h
  exact h

end BooleanUnionSemilatticeAlgebras.R008005
