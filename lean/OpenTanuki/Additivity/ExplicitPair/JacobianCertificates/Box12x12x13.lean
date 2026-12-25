import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box12x12x13.Check0
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box12x12x13.Check1
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box12x12x13.Check2
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box12x12x13.Check3

/-! The binary Jacobian rank of the generic decomposition with 53 terms in format `12 × 12 × 13`.
This is the rank `J((12, 12, 13), 53)` of the full core format. It enters the projection test
with loss zero, the restricted tangent comparison, and the projected tangent seed of the
coordinate strips. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box12x12x13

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
theorem length_sel3 : sel3.length = 351 := by
  decide +kernel

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
every `i < 1851`. -/
theorem sel_ok : checkFrom columnValue sel 0 = true := by
  simp only [sel, List.append_assoc, checkFrom_append, length_sel0, length_sel1, length_sel2, sel0_ok,
    sel1_ok, sel2_ok, sel3_ok, Nat.reduceAdd, Bool.and_self]

/-- There are 1851 selected columns. -/
theorem length_sel : sel.length = 1851 := by
  simp only [sel, List.length_append, length_sel0, length_sel1, length_sel2, length_sel3, Nat.reduceAdd]

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box12x12x13

namespace OpenTanuki.Additivity.ExplicitPair

open MvPolynomial OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

/-- Let `J` be the Jacobian matrix of the entries of the generic sum of 53 pure tensors in format
`12 × 12 × 13`, with respect to the coordinates of the factors, evaluated at the binary point
`jacobianPoint`. Then `J` has rank at least 1851 over `𝔽₂`. -/
theorem le_rank_jacobian_12_12_13 :
    1851 ≤ ((jacobianMatrix (genericEntries (ZMod 2) 12 12 13 53)).map
      (eval jacobianPoint)).rank :=
  le_rank_jacobian _ _ _ Box12x12x13.table Box12x12x13.sel Box12x12x13.length_sel
    Box12x12x13.sel_ok

end OpenTanuki.Additivity.ExplicitPair
