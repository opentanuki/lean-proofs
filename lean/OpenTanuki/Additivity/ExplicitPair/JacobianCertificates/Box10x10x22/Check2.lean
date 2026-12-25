import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box10x10x22.Data

/-! The check of the selected columns `1000` to `1499` of the certificate for the
Jacobian matrix of the generic decomposition with 53 terms in format `10 × 10 × 22`. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box10x10x22

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`1000 ≤ i < 1500`. -/
theorem sel2_ok : checkFrom columnValue sel2 1000 = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box10x10x22
