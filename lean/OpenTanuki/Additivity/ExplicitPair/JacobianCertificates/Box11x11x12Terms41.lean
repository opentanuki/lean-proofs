import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms41.Check0
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms41.Check1
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms41.Check2

/-! The binary Jacobian rank of the generic decomposition with 41 terms in format `11 × 11 × 12`.
This is the rank `J((11, 11, 12), 41)` of the projection test with loss one for the profile
`(0, 0, 1)`, whose modifications cost 25 parameters. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms41

/-- The number of selected columns in part 0. -/
theorem length_sel0 : sel0.length = 500 := by
  decide +kernel

/-- The number of selected columns in part 1. -/
theorem length_sel1 : sel1.length = 500 := by
  decide +kernel

/-- The number of selected columns in part 2. -/
theorem length_sel2 : sel2.length = 312 := by
  decide +kernel

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
every `i < 1312`. -/
theorem sel_ok : checkFrom columnValue sel 0 = true := by
  simp only [sel, List.append_assoc, checkFrom_append, length_sel0, length_sel1, sel0_ok, sel1_ok, sel2_ok,
    Nat.reduceAdd, Bool.and_self]

/-- There are 1312 selected columns. -/
theorem length_sel : sel.length = 1312 := by
  simp only [sel, List.length_append, length_sel0, length_sel1, length_sel2, Nat.reduceAdd]

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms41

namespace OpenTanuki.Additivity.ExplicitPair

open MvPolynomial OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

/-- Let `J` be the Jacobian matrix of the entries of the generic sum of 41 pure tensors in format
`11 × 11 × 12`, with respect to the coordinates of the factors, evaluated at the binary point
`jacobianPoint`. Then `J` has rank at least 1312 over `𝔽₂`. -/
theorem le_rank_jacobian_11_11_12_terms41 :
    1312 ≤ ((jacobianMatrix (genericEntries (ZMod 2) 11 11 12 41)).map
      (eval jacobianPoint)).rank :=
  le_rank_jacobian _ _ _ Box11x11x12Terms41.table Box11x11x12Terms41.sel Box11x11x12Terms41.length_sel
    Box11x11x12Terms41.sel_ok

end OpenTanuki.Additivity.ExplicitPair
