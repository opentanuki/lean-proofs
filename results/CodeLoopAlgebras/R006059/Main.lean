import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.CodeLoopAlgebras
import Catalogue.RankHelpers.CodeLoops
/-! Over every field, the right division `[a] / [b] := [a / b]` of the code loop algebra, for the
code loop of a doubly even code `C` with `2^k` words, numbered by `e`, has tensor rank at least
`2^(k+1)`. The quotients `1 / b` run through every element of the loop as `b` does, so the values
span the whole algebra, which has dimension `2^(k+1)`. -/

namespace CodeLoopAlgebras.R006059

open OpenTanuki Catalogue Module

/-- Over every field `F`, the right division `[a] / [b] := [a / b]` of the code loop algebra has
tensor rank at least `2^(k+1)`. -/
theorem main {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : Structures.IsDoublyEven C) (f :
    Structures.CodeFactorSet C) {k : ℕ} (e : C ≃ Fin (2 ^ k)) (F : Type*) [Field F] :
    2 ^ (k + 1) ≤ bilinearRank (codeLoopAlgebraRightDivision hC f F) := by
  have hc : Nat.card (CodeLoops hC f) = 2 ^ (k + 1) :=
    (finrank_monoidAlgebra F (CodeLoops hC f)).symm.trans
    (finrank_eq_of_basis (CodeLoopAlgebras.basis hC f F e))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.rdiv
    (codeLoopAlgebraRightDivision hC f F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.rdiv a b) 1
    (fun k => ⟨Structures.Quasigroup.ldiv k 1, by
      calc Structures.Quasigroup.rdiv 1 (Structures.Quasigroup.ldiv k 1)
          = Structures.Quasigroup.rdiv (k * Structures.Quasigroup.ldiv k 1)
              (Structures.Quasigroup.ldiv k 1) := by rw [Structures.Quasigroup.mul_ldiv]
        _ = k := Structures.Quasigroup.mul_rdiv k _⟩)
  rw [hc] at h
  exact h

end CodeLoopAlgebras.R006059
