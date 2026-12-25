import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box10x10x22.Data

/-! The check of the selected columns `1500` to `1999` of the certificate for the
Jacobian matrix of the generic decomposition with 53 terms in format `10 × 10 × 22`. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box10x10x22

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`1500 ≤ i < 2000`. -/
theorem sel3_ok : checkFrom columnValue sel3 1500 = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box10x10x22
