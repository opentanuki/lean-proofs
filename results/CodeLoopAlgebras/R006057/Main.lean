import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.CodeLoopAlgebras
import Catalogue.RankHelpers.CodeLoops
/-! Over every field, the left division `[a] \ [b] := [a \ b]` of the code loop algebra, for the
code loop of a doubly even code `C` with `2^k` words, numbered by `e`, has tensor rank at least
`2^(k+1)`. The basis element of the identity is a left unit for the division, since `1 \ b = b`, so
the values span the whole algebra, which has dimension `2^(k+1)`. -/

namespace CodeLoopAlgebras.R006057

open OpenTanuki Catalogue Module

/-- Over every field `F`, the left division `[a] \ [b] := [a \ b]` of the code loop algebra has
tensor rank at least `2^(k+1)`. -/
theorem main {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : Structures.IsDoublyEven C) (f :
    Structures.CodeFactorSet C) {k : ℕ} (e : C ≃ Fin (2 ^ k)) (F : Type*) [Field F] :
    2 ^ (k + 1) ≤ bilinearRank (codeLoopAlgebraLeftDivision hC f F) := by
  have hc : Nat.card (CodeLoops hC f) = 2 ^ (k + 1) :=
    (finrank_monoidAlgebra F (CodeLoops hC f)).symm.trans
    (finrank_eq_of_basis (CodeLoopAlgebras.basis hC f F e))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.ldiv
    (codeLoopAlgebraLeftDivision hC f F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.ldiv a b) 1
    (fun k => ⟨1 * k, Structures.Quasigroup.ldiv_mul 1 k⟩)
  rw [hc] at h
  exact h

end CodeLoopAlgebras.R006057
