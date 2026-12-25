import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25.Check0
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25.Check1
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25.Check2
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25.Check3
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25.Check4

/-! The binary Jacobian rank of the generic decomposition with 53 terms in format `8 × 11 × 25`.
This is the rank `J((8, 11, 25), 53)` of a raw crop box, a starting bound of the coordinate
strips. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box8x11x25

/-- The number of selected columns in part 0. -/
theorem length_sel0 : sel0.length = 500 := by
  decide +kernel

/-- The number of selected columns in part 1. -/
theorem length_sel1 : sel1.length = 500 := by
  decide +kernel

/-- The number of selected columns in part 2. -/
theorem length_sel2 : sel2.length = 500 := by
  decide +kernel

/-- The number of selected columns in part 3. -/
theorem length_sel3 : sel3.length = 500 := by
  decide +kernel

/-- The number of selected columns in part 4. -/
theorem length_sel4 : sel4.length = 200 := by
  decide +kernel

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
every `i < 2200`. -/
theorem sel_ok : checkFrom columnValue sel 0 = true := by
  simp only [sel, List.append_assoc, checkFrom_append, length_sel0, length_sel1, length_sel2, length_sel3,
    sel0_ok, sel1_ok, sel2_ok, sel3_ok, sel4_ok, Nat.reduceAdd, Bool.and_self]

/-- There are 2200 selected columns. -/
theorem length_sel : sel.length = 2200 := by
  simp only [sel, List.length_append, length_sel0, length_sel1, length_sel2, length_sel3, length_sel4,
    Nat.reduceAdd]

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box8x11x25

namespace OpenTanuki.Additivity.ExplicitPair

open MvPolynomial OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

/-- Let `J` be the Jacobian matrix of the entries of the generic sum of 53 pure tensors in format
`8 × 11 × 25`, with respect to the coordinates of the factors, evaluated at the binary point
`jacobianPoint`. Then `J` has rank at least 2200 over `𝔽₂`. -/
theorem le_rank_jacobian_8_11_25 :
    2200 ≤ ((jacobianMatrix (genericEntries (ZMod 2) 8 11 25 53)).map
      (eval jacobianPoint)).rank :=
  le_rank_jacobian _ _ _ Box8x11x25.table Box8x11x25.sel Box8x11x25.length_sel
    Box8x11x25.sel_ok

end OpenTanuki.Additivity.ExplicitPair
