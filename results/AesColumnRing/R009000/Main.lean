import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.AesColumnRing

/-! Over the field `K` with two elements, multiplication in the AES column ring
`F[x]/(x^4 + 1)`, where `F` is the AES field, has tensor rank at least `63`. In characteristic
two `x^4 + 1 = (x + 1)^4`, so the ring is a local algebra of dimension `32` over `K`, and a local
algebra of dimension `n` has multiplication rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace AesColumnRing.R009000

open OpenTanuki Catalogue Module

/-- Over the field with two elements, multiplication in the AES column ring, a local
algebra of dimension `32` with the basis `y^a x^b`, has tensor rank at least `2 · 32 - 1 = 63`. -/
theorem main :
    haveI := Module.Finite.of_basis AesColumnRing.basis
    63 ≤ bilinearRank aesColumnRingMultiplication := by
  have := Module.Finite.of_basis AesColumnRing.basis
  have : IsLocalRing AesColumnRing := AesColumnRing.isLocal
  have h := algebraRank_alderStrassen_local (ZMod 2) AesColumnRing
  rw [finrank_eq_of_basis AesColumnRing.basis] at h
  exact h

end AesColumnRing.R009000
