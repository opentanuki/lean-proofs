import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms41.Data

/-! The check of the selected columns `1000` to `1311` of the certificate for the
Jacobian matrix of the generic decomposition with 41 terms in format `11 × 11 × 12`. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms41

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`1000 ≤ i < 1312`. -/
theorem sel2_ok : checkFrom columnValue sel2 1000 = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate.Box11x11x12Terms41
