import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SimpleBolLoopOrder96Algebra

/-! Over every field, the left division `[a] \ [b] := [a \ b]` of `F[B_96]`, for the simple Bol loop
`B_96` of order 96, has tensor rank at least `96`. The basis element of the identity is a left unit
for the division, since `1 \ b = b`, so the values span the whole algebra, which has dimension `96`.
-/

namespace SimpleBolLoopOrder96Algebra.R006036

open OpenTanuki Catalogue Module

/-- Over every field `F`, the left division `[a] \ [b] := [a \ b]` of `F[B_96]` has tensor rank at
least `96`. -/
theorem main (F : Type*) [Field F] :
    96 ≤ bilinearRank (simpleBolLoopAlgebraLeftDivision F) := by
  have hc : Nat.card (SimpleBolLoopOrder96) = 96 :=
    (finrank_monoidAlgebra F (SimpleBolLoopOrder96)).symm.trans
    (finrank_eq_of_basis (SimpleBolLoopOrder96Algebra.basis F))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.ldiv
    (simpleBolLoopAlgebraLeftDivision F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.ldiv a b) 1
    (fun k => ⟨1 * k, Structures.Quasigroup.ldiv_mul 1 k⟩)
  rw [hc] at h
  exact h

end SimpleBolLoopOrder96Algebra.R006036
