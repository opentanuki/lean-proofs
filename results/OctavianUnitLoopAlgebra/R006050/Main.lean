import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.OctavianUnitLoopAlgebra

/-! Over every field, the left division `[a] \ [b] := [a \ b]` of the unit octavian loop algebra,
for the loop of the 240 unit octavians, has tensor rank at least `240`. The basis element of the
identity is a left unit for the division, since `1 \ b = b`, so the values span the whole algebra,
which has dimension `240`. -/

namespace OctavianUnitLoopAlgebra.R006050

open OpenTanuki Catalogue Module

/-- Over every field `F`, the left division `[a] \ [b] := [a \ b]` of the unit octavian loop algebra
has tensor rank at least `240`. -/
theorem main (F : Type*) [Field F] :
    240 ≤ bilinearRank (unitOctavianLoopAlgebraLeftDivision F) := by
  have hc : Nat.card (OctavianUnitLoop) = 240 :=
    (finrank_monoidAlgebra F (OctavianUnitLoop)).symm.trans
    (finrank_eq_of_basis (OctavianUnitLoopAlgebra.basis F))
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.ldiv
    (unitOctavianLoopAlgebraLeftDivision F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.ldiv a b) 1
    (fun k => ⟨1 * k, Structures.Quasigroup.ldiv_mul 1 k⟩)
  rw [hc] at h
  exact h

end OctavianUnitLoopAlgebra.R006050
