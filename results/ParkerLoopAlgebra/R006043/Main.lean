import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ParkerLoopAlgebra
import Catalogue.RankHelpers.CodeLoops
/-! Over every field, the left division `[a] \ [b] := [a \ b]` of the Parker loop algebra, for the
Parker loop of order `2^13 = 8192`, has tensor rank at least `8192`. The basis element of the
identity is a left unit for the division, since `1 \ b = b`, so the values span the whole algebra,
which has dimension `8192`. -/

namespace ParkerLoopAlgebra.R006043

open OpenTanuki Catalogue Module

/-- Over every field `F`, the left division `[a] \ [b] := [a \ b]` of the Parker loop algebra has
tensor rank at least `8192`. -/
theorem main (F : Type*) [Field F] :
    8192 ≤ bilinearRank (parkerLoopAlgebraLeftDivision F) := by
  have hc : Nat.card (ParkerLoop) = 8192 :=
    (finrank_monoidAlgebra F (ParkerLoop)).symm.trans
    (finrank_eq_of_basis (ParkerLoopAlgebra.basis F))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.ldiv
    (parkerLoopAlgebraLeftDivision F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.ldiv a b) 1
    (fun k => ⟨1 * k, Structures.Quasigroup.ldiv_mul 1 k⟩)
  rw [hc] at h
  exact h

end ParkerLoopAlgebra.R006043
