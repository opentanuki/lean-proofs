import OpenTanuki.Algebra.NaiveBounds
import Catalogue.BooleanUnionSemilatticeAlgebras

/-! Over every field `F`, multiplication in the union semilattice algebra `F[2^[n], ∪]` of the
subsets of `{1, …, n}` has tensor rank at most `4 ^ n`: one product for each pair of basis elements
of the algebra, which has dimension `2 ^ n`. -/

namespace BooleanUnionSemilatticeAlgebras.R008006

open OpenTanuki Catalogue Module

/-- `BooleanUnionSemilatticeAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (BooleanUnionSemilatticeAlgebras n S) :=
  Module.Free.of_basis (Catalogue.BooleanUnionSemilatticeAlgebras.basis n S)

/-- `BooleanUnionSemilatticeAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (BooleanUnionSemilatticeAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.BooleanUnionSemilatticeAlgebras.basis n S)

/-- Over every field `F`, multiplication in the union semilattice algebra `F[2^[n], ∪]` of the
subsets of `{1, …, n}` has tensor rank at most `4 ^ n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (booleanSemilatticeMultiplication n F) ≤ (2 ^ n) * (2 ^ n) := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := BooleanUnionSemilatticeAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.BooleanUnionSemilatticeAlgebras.basis n F)] at h
  exact h

end BooleanUnionSemilatticeAlgebras.R008006
