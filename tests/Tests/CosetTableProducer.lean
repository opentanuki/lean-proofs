import OpenTanuki.GroupTheory.Certificates.CosetTable
import Mathlib.Data.Fin.VecNotation

/-! A finite coset action and free-group witnesses for its transitions.
The checked certificate gives the index of the specified subgroup. -/

namespace OpenTanuki.Tests.CosetTableProducer

open OpenTanuki.GroupTheory

set_option maxRecDepth 10000 in
private def image0 : Equiv.Perm (Fin 2) where
  toFun := ![1, 0]
  invFun := ![1, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxRecDepth 10000 in
private def image1 : Equiv.Perm (Fin 2) where
  toFun := ![0, 1]
  invFun := ![0, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The relators of the presentation. -/
def relations : List (GroupWord 2) := [[(0, true), (0, true)], [(1, true), (1, true), (1, true)], [(0, true), (1, true), (0, true), (1, true)]]

/-- The words generating the subgroup. -/
def subgroupGenerators : List (GroupWord 2) := [[(1, true), (1, true)]]

set_option maxRecDepth 10000 in
private def positive_subgroupWords : Fin 2 → Fin 2 → GroupWord 1 :=
  ![![[], []],
    ![[(0, false)], [(0, true)]]]

set_option maxRecDepth 10000 in
private def negative_subgroupWords : Fin 2 → Fin 2 → GroupWord 1 :=
  ![![[], []],
    ![[(0, false), (0, false)], [(0, false)]]]

set_option maxRecDepth 10000 in
private def positive_derivations : Fin 2 → Fin 2 → List (GroupWord 2 × Fin 3 × Bool) :=
  ![![[], [([], 0, true)]],
    ![[([(1, true), (1, true)], 1, true)], [([(1, false), (1, false)], 0, false), ([(1, false), (1, false)], 2, true), ([], 1, false)]]]

set_option maxRecDepth 10000 in
private def negative_derivations : Fin 2 → Fin 2 → List (GroupWord 2 × Fin 3 × Bool) :=
  ![![[([], 0, false)], []],
    ![[([(1, true), (1, true), (1, true), (1, true)], 1, true)], [([(1, true), (1, true)], 1, true), ([], 2, false), ([], 0, true)]]]

set_option maxRecDepth 10000 in
/-- The coset action, representatives, and transition witnesses. -/
def certificate : CosetTable 2 2 relations subgroupGenerators where
  base := 0
  images := ![image0, image1]
  representative := ![[], [(0, true)]]
  subgroupWord a b := if b then positive_subgroupWords a else negative_subgroupWords a
  derivation a b := if b then positive_derivations a else negative_derivations a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- Every listed transition is checked in the free group. -/
theorem checked : certificate.check = true := by decide +kernel

/-- The resulting index of the specified subgroup in the presented group. -/
theorem subgroup_index : (CosetTable.subgroup relations subgroupGenerators).index = 2 :=
  certificate.index_eq checked

end OpenTanuki.Tests.CosetTableProducer
