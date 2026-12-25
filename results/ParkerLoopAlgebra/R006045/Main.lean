import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ParkerLoopAlgebra
import Catalogue.RankHelpers.CodeLoops
/-! Over every field, the right division `[a] / [b] := [a / b]` of the Parker loop algebra, for the
Parker loop of order `2^13 = 8192`, has tensor rank at least `8192`. The quotients `1 / b` run
through every element of the loop as `b` does, so the values span the whole algebra, which has
dimension `8192`. -/

namespace ParkerLoopAlgebra.R006045

open OpenTanuki Catalogue Module

/-- Over every field `F`, the right division `[a] / [b] := [a / b]` of the Parker loop algebra has
tensor rank at least `8192`. -/
theorem main (F : Type*) [Field F] :
    8192 ≤ bilinearRank (parkerLoopAlgebraRightDivision F) := by
  have hc : Nat.card (ParkerLoop) = 8192 :=
    (finrank_monoidAlgebra F (ParkerLoop)).symm.trans
    (finrank_eq_of_basis (ParkerLoopAlgebra.basis F))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.rdiv
    (parkerLoopAlgebraRightDivision F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.rdiv a b) 1
    (fun k => ⟨Structures.Quasigroup.ldiv k 1, by
      calc Structures.Quasigroup.rdiv 1 (Structures.Quasigroup.ldiv k 1)
          = Structures.Quasigroup.rdiv (k * Structures.Quasigroup.ldiv k 1)
              (Structures.Quasigroup.ldiv k 1) := by rw [Structures.Quasigroup.mul_ldiv]
        _ = k := Structures.Quasigroup.mul_rdiv k _⟩)
  rw [hc] at h
  exact h

end ParkerLoopAlgebra.R006045
