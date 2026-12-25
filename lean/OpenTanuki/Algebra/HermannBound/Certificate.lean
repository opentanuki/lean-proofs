import OpenTanuki.Algebra.HermannBound
import OpenTanuki.Algebra.EffectiveCertificate

/-!
# Proofs of the stated degree bounds for linear systems and certificates

The module `OpenTanuki.Algebra.EffectiveCertificate` states two propositions about a field `F`
and the polynomial ring `F[X₁, ..., X_N]`. The first, `HermannLinearBound`, says that a solvable
system `A y = b` of `m` equations whose coefficients have total degree at most `d` has a solution
of total degree at most `(2md)^{2^N}`. The second, `EffectiveCertificateBound`, says that
polynomials of total degree at most `d` that generate the unit ideal satisfy
`1 = g₁ f₁ + ... + g_s f_s` with every `gᵢ` of total degree at most `(2d)^{2^N}`.

Both bounds are due to Hermann, in the form given by M. Aschenbrenner, *Ideal membership in
polynomial rings over the integers*, J. Amer. Math. Soc. 17 (2004), 407-441, §3, Theorem 3.4.
This module proves both propositions from `OpenTanuki.Hermann.exists_solution_totalDegree_le`.
-/

universe u

namespace OpenTanuki

/-- Hermann's bound `(2md)^{2^N}` for linear systems over polynomial rings holds over every
field. -/
theorem hermannLinearBound : HermannLinearBound.{u} := by
  intro F _ N m n d A b hA hb hsol
  obtain ⟨y, hy, hdeg⟩ := Hermann.exists_solution_totalDegree_le A b hA hb hsol
  exact ⟨y, hy, fun j => by simpa using hdeg j⟩

/-- The degree bound `(2d)^{2^N}` for certificates of the unit ideal holds over every field. -/
theorem effectiveCertificateBound : EffectiveCertificateBound.{u} :=
  hermannLinearBound.effectiveCertificateBound

end OpenTanuki
