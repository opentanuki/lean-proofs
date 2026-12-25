import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25.Data

/-! The check of the selected columns `2000` to `2199` of the certificate for the
Jacobian matrix of the generic decomposition with 53 terms in format `8 × 11 × 25`. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box8x11x25

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`2000 ≤ i < 2200`. -/
theorem sel4_ok : checkFrom columnValue sel4 2000 = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box8x11x25
