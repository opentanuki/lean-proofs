import Tests.FiniteReps
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The alternating group of degree 5 with GAP's conjugacy classes, checked as a labeling of the
classes, and two generators checked to generate it. Its conjugacy class scheme and the central
character eigenmatrix over `CycModel 60` are tested in `Tests.AssociationSchemes`. -/

namespace OpenTanuki.Tests.FiniteReps

noncomputable section

open RepresentationTheory GroupTheory FieldTheory

namespace A5

abbrev G : Type := alternatingGroup (Fin 5)

/-- The elements in the enumeration of the GAP computation. -/
def elems : List G := [⟨mkPerm ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 2, 3, 1, 4] ![0, 3, 1, 2, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 2, 4, 3, 1] ![0, 4, 1, 3, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 3, 1, 2, 4] ![0, 2, 3, 1, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 3, 2, 4, 1] ![0, 4, 2, 1, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 3, 4, 1, 2] ![0, 3, 4, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 4, 1, 3, 2] ![0, 2, 4, 3, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 4, 2, 1, 3] ![0, 3, 2, 4, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![0, 4, 3, 2, 1] ![0, 4, 3, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 0, 2, 4, 3] ![1, 0, 2, 4, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 0, 4, 3, 2] ![1, 0, 4, 3, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 2, 0, 3, 4] ![2, 0, 1, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 2, 4, 0, 3] ![3, 0, 1, 4, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 3, 0, 4, 2] ![2, 0, 4, 1, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 3, 2, 0, 4] ![3, 0, 2, 1, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 3, 4, 2, 0] ![4, 0, 3, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 4, 0, 2, 3] ![2, 0, 3, 4, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 4, 2, 3, 0] ![4, 0, 2, 3, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 4, 3, 0, 2] ![3, 0, 4, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 0, 1, 3, 4] ![1, 2, 0, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 0, 3, 4, 1] ![1, 4, 0, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 0, 4, 1, 3] ![1, 3, 0, 4, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 1, 0, 4, 3] ![2, 1, 0, 4, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 1, 3, 0, 4] ![3, 1, 0, 2, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 1, 4, 3, 0] ![4, 1, 0, 3, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 3, 0, 1, 4] ![2, 3, 0, 1, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 3, 1, 4, 0] ![4, 2, 0, 1, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 3, 4, 0, 1] ![3, 4, 0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 4, 0, 3, 1] ![2, 4, 0, 3, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 4, 1, 0, 3] ![3, 2, 0, 4, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![2, 4, 3, 1, 0] ![4, 3, 0, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 0, 1, 4, 2] ![1, 2, 4, 0, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 0, 2, 1, 4] ![1, 3, 2, 0, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 0, 4, 2, 1] ![1, 4, 3, 0, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 1, 0, 2, 4] ![2, 1, 3, 0, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 1, 2, 4, 0] ![4, 1, 2, 0, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 1, 4, 0, 2] ![3, 1, 4, 0, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 2, 0, 4, 1] ![2, 4, 1, 0, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 2, 4, 1, 0] ![4, 3, 1, 0, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 4, 0, 1, 2] ![2, 3, 4, 0, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 4, 1, 2, 0] ![4, 2, 3, 0, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![3, 4, 2, 0, 1] ![3, 4, 2, 0, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 0, 1, 2, 3] ![1, 2, 3, 4, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 0, 2, 3, 1] ![1, 4, 2, 3, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 0, 3, 1, 2] ![1, 3, 4, 2, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 1, 0, 3, 2] ![2, 1, 4, 3, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 1, 2, 0, 3] ![3, 1, 2, 4, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 1, 3, 2, 0] ![4, 1, 3, 2, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 2, 0, 1, 3] ![2, 3, 1, 4, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 2, 1, 3, 0] ![4, 2, 1, 3, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 2, 3, 0, 1] ![3, 4, 1, 2, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 3, 0, 2, 1] ![2, 4, 3, 1, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 3, 1, 0, 2] ![3, 2, 4, 1, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![4, 3, 2, 1, 0] ![4, 3, 2, 1, 0], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]

theorem elems_nodup : elems.Nodup := by decide

theorem mem_elems : ∀ g : G, g ∈ elems :=
  mem_of_nodup_of_length_eq elems_nodup (by rw [card_alternatingGroup, Fintype.card_fin]; rfl)

/-- The enumeration of the group. -/
def e : G ≃ Fin 60 := (List.Nodup.getEquivOfForallMemList elems elems_nodup mem_elems).symm

def gens : List G := [⟨mkPerm ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨mkPerm ![1, 2, 0, 3, 4] ![2, 0, 1, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]

theorem generates : checkGenerates e gens 8 = true := by decide +kernel

/-- The conjugacy classes computed by GAP, with conjugators to their representatives. -/
def classes : ConjugacyClassData 60 5 :=
  ⟨![0, 1, 3, 16, 17],
   ![0, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 1, 3, 4, 3, 1, 4, 4, 1, 3, 1, 4, 3, 2, 1, 1, 2, 4, 4, 2, 3, 3, 4, 1, 3, 1, 1, 2, 3, 2, 3, 4, 4, 2, 3, 1, 4, 1, 1, 2, 4, 2, 4, 3, 3, 2],
   ![0, 0, 12, 0, 48, 6, 9, 24, 5, 36, 3, 7, 35, 59, 44, 45, 0, 0, 1, 54, 1, 2, 30, 2, 57, 4, 5, 20, 21, 39, 53, 3, 5, 46, 3, 4, 8, 33, 7, 51, 15, 22, 8, 55, 6, 6, 7, 29, 11, 42, 10, 18, 27, 16, 11, 40, 9, 9, 10, 31]⟩

theorem classes_check : classes.check e = true := by decide +kernel

/-- The group has five conjugacy classes. -/
theorem card_conjClasses : Nat.card (ConjClasses G) = 5 := classes.card_conjClasses e classes_check

end A5

end

end OpenTanuki.Tests.FiniteReps
