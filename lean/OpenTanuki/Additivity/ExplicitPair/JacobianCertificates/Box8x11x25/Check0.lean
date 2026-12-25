import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25.Data

/-! The check of the selected columns `0` to `499` of the certificate for the
Jacobian matrix of the generic decomposition with 53 terms in format `8 × 11 × 25`. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box8x11x25

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`0 ≤ i < 500`. -/
theorem sel0_ok : checkFrom columnValue sel0 0 = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box8x11x25
