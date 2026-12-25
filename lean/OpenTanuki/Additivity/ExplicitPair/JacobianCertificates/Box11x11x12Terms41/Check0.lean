import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms41.Data

/-! The check of the selected columns `0` to `499` of the certificate for the
Jacobian matrix of the generic decomposition with 41 terms in format `11 × 11 × 12`. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms41

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`0 ≤ i < 500`. -/
theorem sel0_ok : checkFrom columnValue sel0 0 = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms41
