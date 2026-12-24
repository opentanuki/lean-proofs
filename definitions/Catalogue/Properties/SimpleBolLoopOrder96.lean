import Catalogue.Properties.SimpleBolLoopOrder96RightBol
import Catalogue.Properties.Support.LoopsQuasigroups
import Catalogue.Properties.Support.UnprovedFoundationsLoops

/-! The properties of the simple Bol loop `B_96` of order 96 that the record O000614 asserts.

* `B_96` is a right Bol loop (`isRightBolLoop`): the identity `((zx)y)x = z((xy)x)` is checked on
  the table of the product in `Properties/SimpleBolLoopOrder96RightBol.lean` (`mulTable_rightBol`).
* The products of the elements numbered `1`, `0`, `2`, `16`, `28`, `32` refute the left Bol
  identity, the Moufang identity, the flexible law, associativity, commutativity, and the left
  inverse property (`not_isLeftBolLoop`, `not_isMoufangLoop`, `not_isFlexible`,
  `not_isAssociative`, `not_isCommutative`, `not_isIPLoop`).
* `B_96` is simple (`isSimpleLoop`): the generators `x ↦ (ab)∖(a(bx))` and `x ↦ (ba)∖((bx)a)` of
  its inner mapping group carry the element numbered `1` to every element other than the identity
  in at most two steps (the tree `treeParent`, computed from the table), so a normal subloop
  containing an element other than the identity contains every element. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace SimpleBolLoopOrder96

/-- The element of `B_96` with the number `i`. -/
def el (i : Fin 96) : SimpleBolLoopOrder96 := i

/-- The simple Bol loop `B_96` of order 96 is a right Bol loop: `((zx)y)x = z((xy)x)` for all
`x, y, z ∈ B_96`. -/
instance isRightBolLoop : IsRightBolLoop SimpleBolLoopOrder96 where
  right_bol x y z := mulTable_rightBol x y z

/-- The simple Bol loop `B_96` is not a left Bol loop:
`x(y(xz)) ≠ (x(yx))z` for the elements `x, y, z` numbered `1, 0, 32`. -/
theorem not_isLeftBolLoop : ¬IsLeftBolLoop SimpleBolLoopOrder96 := by
  intro h
  have h' := h.left_bol (el 1) (el 0) (el 32)
  revert h'
  decide +kernel

/-- The simple Bol loop `B_96` is not a Moufang loop:
`(xy)(zx) ≠ x((yz)x)` for the elements `x, y, z` numbered `1, 2, 16`. -/
theorem not_isMoufangLoop : ¬IsMoufangLoop SimpleBolLoopOrder96 := by
  intro h
  have h' := h.moufang (el 1) (el 2) (el 16)
  revert h'
  decide +kernel

/-- The simple Bol loop `B_96` is not flexible: `(xy)x ≠ x(yx)` for the elements `x, y`
numbered `1, 32`. -/
theorem not_isFlexible : ¬IsFlexible SimpleBolLoopOrder96 := by
  intro h
  have h' := h (el 1) (el 32)
  revert h'
  decide +kernel

/-- The simple Bol loop `B_96` is not associative: `(xy)z ≠ x(yz)` for the elements `x, y, z`
numbered `1, 1, 32`. -/
theorem not_isAssociative : ¬Properties.IsAssociative SimpleBolLoopOrder96 :=
  not_isAssociative_of_ne (x := el 1) (y := el 1) (z := el 32) (by decide +kernel)

/-- The simple Bol loop `B_96` is not commutative: `xy ≠ yx` for the elements `x, y` numbered
`1, 28`. -/
theorem not_isCommutative : ¬Properties.IsCommutative SimpleBolLoopOrder96 :=
  not_isCommutative_of_ne (x := el 1) (y := el 28) (by decide +kernel)

/-- The simple Bol loop `B_96` does not have the inverse property: `x⁻¹(xy) ≠ y` for the elements
`x, y` numbered `1, 32`, where `x⁻¹` is the left inverse of `x`. -/
theorem not_isIPLoop : ¬IsIPLoop SimpleBolLoopOrder96 := by
  intro h
  have h' := h.left_inverse (el 1) (el 32)
  revert h'
  decide +kernel

/-- The parent of each element in a tree of inner images rooted at the element numbered `1`, read
by the element's number. -/
def treeParent : List ℕ := [
  0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 1, 1, 1, 1, 1, 1, 1, 1, 12, 12, 12, 12, 12, 12, 12, 12]

/-- Whether each element of the tree is the image of its parent under `x ↦ (ab)∖(a(bx))`
(`true`) or under `x ↦ (ba)∖((bx)a)` (`false`). -/
def treeKind : List Bool := [
  true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
  true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]

/-- The parameter `a` of the inner mapping that carries each parent to its child. -/
def treeA : List ℕ := [
  0, 0, 20, 1, 16, 16, 3, 20, 5, 16, 4, 2, 1, 16, 32, 72, 17, 16, 16, 17, 21, 20, 20, 21,
  21, 20, 20, 21, 21, 20, 21, 20, 21, 20, 20, 21, 20, 21, 20, 21, 21, 20, 20, 21, 16, 17, 17, 16,
  17, 16, 17, 16, 16, 17, 16, 17, 18, 16, 16, 18, 18, 16, 16, 18, 16, 18, 18, 16, 16, 18, 18, 16,
  49, 48, 48, 49, 49, 48, 48, 49, 18, 16, 16, 18, 18, 16, 16, 18, 32, 34, 34, 32, 34, 32, 32, 34]

/-- The parameter `b` of the inner mapping that carries each parent to its child. -/
def treeB : List ℕ := [
  0, 0, 28, 48, 80, 72, 32, 56, 48, 28, 48, 32, 32, 56, 32, 0, 35, 41, 43, 33, 49, 55, 49, 55,
  52, 50, 52, 50, 41, 43, 43, 41, 51, 48, 53, 54, 33, 35, 35, 33, 48, 51, 54, 53, 33, 43, 41, 35,
  40, 40, 42, 42, 34, 34, 32, 32, 52, 50, 55, 49, 55, 49, 52, 50, 20, 21, 26, 27, 21, 20, 27, 26,
  26, 20, 26, 20, 27, 21, 27, 21, 48, 51, 53, 54, 51, 48, 54, 53, 75, 77, 78, 72, 75, 77, 78, 72]

/-- The depth of each element in the tree. -/
def treeDepth : List ℕ := [
  0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]


/-- The element of `B_96` whose number is the entry `i` of the list `l`. -/
def treeEl (l : List ℕ) (i : SimpleBolLoopOrder96) : SimpleBolLoopOrder96 :=
  el (Fin.ofNat 96 (l.getD (i : Fin 96).val 0))

/-- The parents, inner mappings, and depths of `treeParent`, `treeKind`, `treeA`, `treeB`, and
`treeDepth` form a tree of inner images rooted at the element numbered `1` that contains every
element other than the identity. -/
theorem tree_spec (y : SimpleBolLoopOrder96) (hy1 : y ≠ 1) (hyg : y ≠ el 1) :
    treeEl treeParent y ≠ 1 ∧
      treeDepth.getD (treeEl treeParent y : Fin 96).val 0 < treeDepth.getD (y : Fin 96).val 0 ∧
      y = if treeKind.getD (y : Fin 96).val true then
          Loop.normalizeTranslation (Quasigroup.mulLeft (treeEl treeA y)) (treeEl treeB y)
            (treeEl treeParent y)
        else Loop.normalizeTranslation (Quasigroup.mulRight (treeEl treeA y)) (treeEl treeB y)
            (treeEl treeParent y) := by
  revert y
  decide +kernel

/-- The simple Bol loop `B_96` of order 96 is simple: its only normal subloops are the identity
subloop and `B_96` itself, since the inner mappings carry the element numbered `1` to every element
other than the identity and every such element back to it. -/
theorem isSimpleLoop : IsSimpleLoop SimpleBolLoopOrder96 := by
  have : Nontrivial SimpleBolLoopOrder96 := ⟨⟨el 0, el 1, by decide⟩⟩
  exact isSimpleLoop_of_innerTree (el 1) (treeEl treeParent)
    (fun y => treeKind.getD (y : Fin 96).val true) (treeEl treeA) (treeEl treeB)
    (fun y => treeDepth.getD (y : Fin 96).val 0) tree_spec

end SimpleBolLoopOrder96

end Catalogue
