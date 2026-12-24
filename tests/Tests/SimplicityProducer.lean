import OpenTanuki.GroupTheory.Certificates.Simplicity
import OpenTanuki.GroupTheory.Certificates.SchreierSims
import Mathlib.Data.Fin.VecNotation

/-! A finite permutation group with a checked simplicity certificate. -/

namespace OpenTanuki.Tests.SimplicityProducer

open OpenTanuki.GroupTheory

private def gen0 : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 3, 4, 0]
  invFun := ![4, 0, 1, 2, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def gen1 : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 0, 3, 4]
  invFun := ![2, 0, 1, 3, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The indexed generators of the permutation group. -/
def generators : List (Equiv.Perm (Fin 5)) := [gen0, gen1]

/-- The base, transversal words, and stabilizer generators. -/
def certificate : PermGroup.SchreierCertificate 5 2 :=
  [{ basePoint := 0,
     representatives := [[(0, true)], [(0, false)], [(1, false)], [(0, false), (0, false)]],
     stabilizerGenerators := [[(0, false), (1, true)], [(1, true), (0, true), (0, true)], [(1, true), (1, true), (0, true)], [(0, true), (1, true), (0, false)]] },
   { basePoint := 1,
     representatives := [[(1, true), (0, true), (0, true)], [(0, true), (1, true), (0, false)], [(1, true), (1, true), (0, true), (1, true), (0, true), (0, true)]],
     stabilizerGenerators := [[(0, false), (1, true)], [(1, true), (1, true), (0, true)]] },
   { basePoint := 2,
     representatives := [[(0, false), (1, true)], [(1, true), (1, true), (0, true)]],
     stabilizerGenerators := [] }]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- The recorded stabilizer chain passes the Schreier–Sims checks. -/
theorem checked : PermGroup.SchreierCertificate.check generators certificate = true := by decide +kernel

private def enumeration : PermGroup 5 generators ≃ Fin 60 :=
  certificate.enumerate generators checked

private def classes : ConjugacyClassData 60 5 where
  representative := ![0, 1, 3, 12, 14]
  classOf := ![0, 1, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 4, 4, 3, 1, 4, 3, 1, 2, 2, 2, 3, 4, 1, 4, 2, 4, 1, 2, 1, 3, 2, 3, 1, 3, 4, 4, 4, 2, 1, 1, 2, 3, 3, 2, 4, 2, 4, 1, 1, 2, 4, 1, 3, 3, 2, 3]
  conjugator := ![0, 0, 21, 0, 6, 24, 9, 54, 1, 36, 2, 3, 0, 33, 0, 1, 1, 57, 2, 2, 45, 25, 50, 37, 10, 9, 39, 11, 49, 10, 12, 13, 51, 9, 38, 11, 48, 7, 6, 7, 8, 24, 30, 18, 14, 8, 6, 48, 5, 36, 4, 42, 15, 12, 3, 27, 4, 3, 26, 5]

private def simplicity : SimplicityCertificate 60 5 where
  toConjugacyClassData := classes
  expression r target := match r.val, target.val with
    | 1, 12 => [(0, false), (39, false)]
    | 1, 13 => [(33, true)]
    | 2, 12 => [(2, true), (38, true)]
    | 2, 13 => [(1, true), (14, true)]
    | 3, 12 => [(0, true)]
    | 3, 13 => [(1, false), (5, false)]
    | 4, 12 => [(5, true), (5, true)]
    | 4, 13 => [(2, false), (4, true)]
    | _, _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Every nonidentity conjugacy class normally generates the group. -/
theorem simple : IsSimpleGroup (PermGroup _ generators) :=
  simplicity.soundPermGroup enumeration (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
example : IsSimpleGroup (PermGroup _ generators) :=
  classes.soundClassSizes enumeration (by decide +kernel)

end OpenTanuki.Tests.SimplicityProducer
