import Catalogue.Properties.Families.SpinAndPinGroups

/-! The properties of the pin groups `Pin(p, q)` that the record O000866 asserts.

* `Pin(p, q)` is not abelian when `p + q ≥ 2` (`not_isAbelianAlgGroup`), over every nonzero
  commutative ring with `2` invertible: the points `L_{e_1}` and `L_{e_2}` anticommute. The record
  states this for `p ≥ 2`.
* `Pin(p, q)` is not connected when `p + q ≥ 1` (`not_isConnectedAlgGroup`), over every nonzero
  commutative ring with `2` invertible: the determinant `d` of the covering map gives the
  idempotent `(1 + d)/2` of the coordinate ring, equal to `1` at the identity and to `0` at
  `L_{e_1}`. The record states this over a field for `p ≥ 1`.

The claim that the real points of `Pin(n, 0)` are compact is not proved here. -/

namespace Catalogue.PinGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.SpinAndPinGroups

universe u

/-- Let `p + q ≥ 2`, and let `R` be a nonzero commutative ring in which `2` is invertible. Then
the pin group `Pin(p, q)` over `R` is not abelian. -/
theorem not_isAbelianAlgGroup {p q : ℕ} (h : 2 ≤ p + q) (R : Type u) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] : ¬ IsAbelianAlgGroup (PinGroups.{u, u} p q R) :=
  pinGroup_not_isAbelianAlgGroup (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) (signature_mul_self p q R _) (signature_mul_self p q R _)

/-- Let `p + q ≥ 1`, and let `R` be a nonzero commutative ring in which `2` is invertible. Then
the pin group `Pin(p, q)` over `R` is not connected. -/
theorem not_isConnectedAlgGroup {p q : ℕ} (h : 1 ≤ p + q) (R : Type u) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] : ¬ IsConnectedAlgGroup (PinGroups.{u, u} p q R) :=
  pinGroup_not_isConnectedAlgGroup (i := ⟨0, by omega⟩) (signature_mul_self p q R _)

end Catalogue.PinGroups
