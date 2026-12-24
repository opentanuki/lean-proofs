import Mathlib.Algebra.Quandle
import Mathlib.Data.ZMod.Basic

/-! The dihedral quandles: O000650 (Dihedral quandles).

The dihedral quandle `Dih_n` is `ℤ/n` with the operation `x ▷ y := 2y - x`. Mathlib's
`Quandle.Dihedral n` is the same set with the left-handed operation `a ◃ b := 2a - b`, so that
`x ▷ y = y ◃ x`; the product of `DihedralQuandles n` is `x * y := y ◃ x`. -/

namespace Catalogue

/-- The dihedral quandle `Dih_n`: `ℤ/n` with the product `x ▷ y := 2y - x`. -/
def DihedralQuandles (n : ℕ) : Type := Quandle.Dihedral n

namespace DihedralQuandles

variable {n : ℕ}

/-- The element of `Dih_n` given by a residue `x ∈ ℤ/n`. -/
def mk (x : ZMod n) : DihedralQuandles n := x

/-- The residue in `ℤ/n` underlying an element of `Dih_n`. -/
def val (x : DihedralQuandles n) : ZMod n := x

/-- The product `x ▷ y := y ◃ x`, which is `2y - x`, in terms of Mathlib's dihedral quandle. -/
instance : Mul (DihedralQuandles n) := ⟨fun x y => Shelf.act (α := Quandle.Dihedral n) y x⟩

/-- The product of two residues is `x ▷ y = 2y - x`. -/
theorem mk_mul_mk (x y : ZMod n) : mk x * mk y = mk (2 * y - x) := rfl

instance : DecidableEq (DihedralQuandles n) := inferInstanceAs (DecidableEq (ZMod n))

instance [NeZero n] : Fintype (DihedralQuandles n) := inferInstanceAs (Fintype (ZMod n))

/-- The listing of `Dih_n` by the residues `0, …, n - 1`, in this order. -/
def equivFin (n : ℕ) [NeZero n] : DihedralQuandles n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv

end DihedralQuandles

end Catalogue
