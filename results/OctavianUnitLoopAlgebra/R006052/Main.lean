import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.OctavianUnitLoopAlgebra

/-! Over every field, the right division `[a] / [b] := [a / b]` of the unit octavian loop algebra,
for the loop of the 240 unit octavians, has tensor rank at least `240`. The quotients `1 / b` run
through every element of the loop as `b` does, so the values span the whole algebra, which has
dimension `240`. -/

namespace OctavianUnitLoopAlgebra.R006052

open OpenTanuki Catalogue Module

/-- Over every field `F`, the right division `[a] / [b] := [a / b]` of the unit octavian loop
algebra has tensor rank at least `240`. -/
theorem main (F : Type*) [Field F] :
    240 ≤ bilinearRank (unitOctavianLoopAlgebraRightDivision F) := by
  have hc : Nat.card (OctavianUnitLoop) = 240 :=
    (finrank_monoidAlgebra F (OctavianUnitLoop)).symm.trans
    (finrank_eq_of_basis (OctavianUnitLoopAlgebra.basis F))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.rdiv
    (unitOctavianLoopAlgebraRightDivision F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.rdiv a b) 1
    (fun k => ⟨Structures.Quasigroup.ldiv k 1, by
      calc Structures.Quasigroup.rdiv 1 (Structures.Quasigroup.ldiv k 1)
          = Structures.Quasigroup.rdiv (k * Structures.Quasigroup.ldiv k 1)
              (Structures.Quasigroup.ldiv k 1) := by rw [Structures.Quasigroup.mul_ldiv]
        _ = k := Structures.Quasigroup.mul_rdiv k _⟩)
  rw [hc] at h
  exact h

end OctavianUnitLoopAlgebra.R006052
