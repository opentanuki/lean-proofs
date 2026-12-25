import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.BinaryExtensionFields

/-! For a monic irreducible polynomial `g` of degree `n` over the field `K` with two
elements, multiplication in the binary field `K[y]/(g)` has tensor rank at least `2 n - 1` over
`K`. The algebra is a field of dimension `n`, and a simple algebra of dimension `n` has
multiplication rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace BinaryExtensionFields.R009006

open OpenTanuki Catalogue Module

/-- Let `g` be an irreducible polynomial over the field `K` with two elements that is
monic of degree `n`, given by `g.degree ≤ n` and `g.coeff n = 1`. Then multiplication in
`K[y]/(g)` has tensor rank at least `2 n - 1` over `K`. -/
theorem main (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1)
    (hirr : Irreducible g) :
    haveI := Module.Finite.of_basis (BinaryExtensionFields.basis n g hdeg hcoeff)
    2 * n - 1 ≤ bilinearRank (binaryFieldMultiplication g) := by
  have := Module.Finite.of_basis (BinaryExtensionFields.basis n g hdeg hcoeff)
  have : IsSimpleRing (BinaryExtensionFields g) := BinaryExtensionFields.isSimple hirr
  have h := algebraRank_alderStrassen_simple (ZMod 2) (BinaryExtensionFields g)
  rw [finrank_eq_of_basis (BinaryExtensionFields.basis n g hdeg hcoeff)] at h
  exact h

end BinaryExtensionFields.R009006
