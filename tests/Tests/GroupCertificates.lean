import OpenTanuki.GroupTheory.Certificates.CosetTable
import OpenTanuki.GroupTheory.Certificates.Simplicity
import OpenTanuki.GroupTheory.Certificates.SmithNormalForm
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Kernel checks on a two-element presentation, a simplicity certificate, and a Smith form. -/

namespace OpenTanuki.Tests

open GroupTheory Matrix Structures

private def relators : List (GroupWord 1) := [[(0, true), (0, true)]]

private def cosets : CosetTable 1 2 relators [] where
  base := 0
  images _ := Equiv.swap 0 1
  representative i := if i = 0 then [] else [(0, true)]
  subgroupWord _ _ _ := []
  derivation _ positive i :=
    if (if positive then i = 1 else i = 0) then [([], ⟨0, by decide⟩, positive)] else []

private theorem cosets_match : cosets.check = true := by decide +kernel

example : (CosetTable.subgroup relators []).index = 2 := cosets.index_eq cosets_match

example : ({ cosets with derivation := fun _ _ _ => [] } : CosetTable 1 2 relators []).check =
    false := by decide +kernel

private def cyclicTwo : OpTable 2 := OpTable.ofFn fun i j => i + j

private instance : Group cyclicTwo.Carrier := cyclicTwo.group (by decide +kernel)
  (cyclicTwo.carrierEquiv.symm 0) (by decide +kernel) (by decide +kernel)

private def simplicity : SimplicityCertificate 2 2 where
  representative := id
  classOf := id
  conjugator _ := 0
  expression _ i := if i = 0 then [] else [(0, true)]

example : IsSimpleGroup cyclicTwo.Carrier :=
  simplicity.sound cyclicTwo.carrierEquiv (by decide +kernel)

example : IsSimpleGroup cyclicTwo.Carrier :=
  simplicity.toConjugacyClassData.soundClassSizes cyclicTwo.carrierEquiv (by decide +kernel)

example : IsSimpleGroup (alternatingGroup (Fin 5)) :=
  alternatingGroup.isSimpleGroup (by simp)

private def smith : SmithCertificate 2 2 where
  left := of ![![1, 0], ![-2, 1]]
  leftInv := of ![![1, 0], ![2, 1]]
  right := of ![![1, -1], ![0, 1]]
  rightInv := of ![![1, 1], ![0, 1]]
  factors := ![2, 0]

private def relationsMatrix : Matrix (Fin 2) (Fin 2) ℤ := of ![![2, 2], ![4, 4]]

example : smith.check relationsMatrix = true := by decide +kernel

example : ({ smith with factors := ![1, 0] } : SmithCertificate 2 2).check relationsMatrix =
    false := by decide +kernel

end OpenTanuki.Tests
