import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SimpleBolLoopOrder96Algebra

/-! Over every field, the right division `[a] / [b] := [a / b]` of `F[B_96]`, for the simple Bol
loop `B_96` of order 96, has tensor rank at least `96`. The quotients `1 / b` run through every
element of the loop as `b` does, so the values span the whole algebra, which has dimension `96`. -/

namespace SimpleBolLoopOrder96Algebra.R006038

open OpenTanuki Catalogue Module

/-- Over every field `F`, the right division `[a] / [b] := [a / b]` of `F[B_96]` has tensor rank at
least `96`. -/
theorem main (F : Type*) [Field F] :
    96 ≤ bilinearRank (simpleBolLoopAlgebraRightDivision F) := by
  have hc : Nat.card (SimpleBolLoopOrder96) = 96 :=
    (finrank_monoidAlgebra F (SimpleBolLoopOrder96)).symm.trans
    (finrank_eq_of_basis (SimpleBolLoopOrder96Algebra.basis F))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.rdiv
    (simpleBolLoopAlgebraRightDivision F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.rdiv a b) 1
    (fun k => ⟨Structures.Quasigroup.ldiv k 1, by
      calc Structures.Quasigroup.rdiv 1 (Structures.Quasigroup.ldiv k 1)
          = Structures.Quasigroup.rdiv (k * Structures.Quasigroup.ldiv k 1)
              (Structures.Quasigroup.ldiv k 1) := by rw [Structures.Quasigroup.mul_ldiv]
        _ = k := Structures.Quasigroup.mul_rdiv k _⟩)
  rw [hc] at h
  exact h

end SimpleBolLoopOrder96Algebra.R006038
