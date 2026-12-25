import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.CodeLoopAlgebras
import Catalogue.RankHelpers.CodeLoops
/-! Over every field, multiplication in the code loop algebra, for the code loop of a doubly even
code `C` with `2^k` words, numbered by `e`, has tensor rank at least `2^(k+1)`. The algebra is
unital of dimension `2^(k+1)`, so every element is the product of the identity with itself, and the
values of multiplication span the whole algebra. -/

namespace CodeLoopAlgebras.R006055

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the code loop algebra has tensor rank at least
`2^(k+1)`. -/
theorem main {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : Structures.IsDoublyEven C) (f :
    Structures.CodeFactorSet C) {k : ℕ} (e : C ≃ Fin (2 ^ k)) (F : Type*) [Field F] :
    2 ^ (k + 1) ≤ bilinearRank (codeLoopAlgebraMultiplication hC f F) := by
  have h := finrank_le_algebraRank F (CodeLoopAlgebras hC f F)
  rw [finrank_eq_of_basis (CodeLoopAlgebras.basis hC f F e)] at h
  exact h

end CodeLoopAlgebras.R006055
