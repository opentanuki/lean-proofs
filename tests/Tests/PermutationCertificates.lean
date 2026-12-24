import OpenTanuki.GroupTheory.Certificates.SchreierSims
import Mathlib.Data.Fin.VecNotation

/-! The dihedral group on four points has a checked stabilizer chain with eight elements.
Its enumeration and membership witnesses compute in the kernel. The symmetric group on the
same points has a checked chain with filtered stabilizer generators. -/

namespace OpenTanuki.Tests

open GroupTheory

private def rotation : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def reflection : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 2, 1]
  invFun := ![0, 3, 2, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def generators : List (Equiv.Perm (Fin 4)) := [rotation, reflection]

private def certificate : PermGroup.SchreierCertificate 4 2 :=
  [{ basePoint := 0
     representatives := [[(0, true)], [(0, false)], [(0, true), (0, true)]]
     stabilizerGenerators := [[(1, true)]] },
   { basePoint := 1
     representatives := [[(1, true)]]
     stabilizerGenerators := [] }]

private theorem checked : certificate.check generators = true := by decide +kernel

example : Nat.card (PermGroup 4 generators) = 8 := certificate.natCard_eq_order generators checked

private def enumeration : PermGroup 4 generators ≃ Fin 8 :=
  certificate.enumerate generators checked

example : (enumeration.symm 3).val = rotation * reflection := by decide +kernel

example : @Fintype.card (PermGroup 4 generators) (certificate.fintype generators checked) = 8 := by
  decide +kernel

private def witness : Option (GroupWord 2) :=
  certificate.witnessWord? generators checked (rotation * reflection)

example : witness = some [(0, true), (1, true)] := by decide +kernel

example : certificate.witnessWord? generators checked (Equiv.swap 0 1) = none := by decide +kernel

example : PermGroup.SchreierCertificate.check generators (certificate.take 1) = false := by
  decide +kernel

private def symmetricGenerators : List (Equiv.Perm (Fin 4)) := [rotation, Equiv.swap 0 1]

private def lastSwap : GroupWord 2 :=
  [(0, false), (1, false), (0, true), (1, true), (0, false)]

private def filteredCertificate : PermGroup.SchreierCertificate 4 2 :=
  [{ basePoint := 0
     representatives := [[(0, true)], [(0, false)], [(0, true), (0, true)]]
     stabilizerGenerators := [[(0, false), (1, true)], [(1, true), (0, true)], lastSwap] },
   { basePoint := 1
     representatives := [[(0, false), (1, true)], [(1, true), (0, true)]]
     stabilizerGenerators := [lastSwap] },
   { basePoint := 2
     representatives := [lastSwap]
     stabilizerGenerators := [] }]

private theorem filteredChecked : filteredCertificate.check symmetricGenerators = true := by
  decide +kernel

example : Nat.card (PermGroup 4 symmetricGenerators) = 24 :=
  filteredCertificate.natCard_eq_order symmetricGenerators filteredChecked

end OpenTanuki.Tests
