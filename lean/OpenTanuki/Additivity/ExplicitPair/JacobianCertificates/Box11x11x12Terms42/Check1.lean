import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms42.Data

/-! The check of the selected columns `500` to `999` of the certificate for the
Jacobian matrix of the generic decomposition with 42 terms in format `11 × 11 × 12`. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms42

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`500 ≤ i < 1000`. -/
theorem sel1_ok : checkFrom columnValue sel1 500 = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms42
