import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.PairingQuadraticExtensionFields

/-! For a prime `p` and a non-square `β` of `K = ZMod p`, multiplication in
`K[u]/(u^2 - β)` has tensor rank at least `3` over `K`. The algebra is a field of dimension `2`
over `K`, and a simple algebra of dimension `n` has multiplication rank at least `2 n - 1` by the
Alder–Strassen bound. -/

namespace PairingQuadraticExtensionFields.R009032

open OpenTanuki Catalogue Module

/-- For a prime `p` and a non-square `β` of `ZMod p`, multiplication in the field
`ZMod p[u]/(u^2 - β)` has tensor rank at least `2 · 2 - 1 = 3` over `ZMod p`. -/
theorem main (p : ℕ) [Fact p.Prime] (β : ZMod p) (hβ : ¬IsSquare β) :
    haveI := Module.Finite.of_basis (PairingQuadraticExtensionFields.basis p β)
    3 ≤ bilinearRank (fp2Multiplication p β) := by
  have := Module.Finite.of_basis (PairingQuadraticExtensionFields.basis p β)
  have : IsSimpleRing (PairingQuadraticExtensionFields p β) := PairingQuadraticExtensionFields.isSimple p hβ
  have h := algebraRank_alderStrassen_simple (ZMod p) (PairingQuadraticExtensionFields p β)
  rw [finrank_eq_of_basis (PairingQuadraticExtensionFields.basis p β)] at h
  exact h

end PairingQuadraticExtensionFields.R009032
