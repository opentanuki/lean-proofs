import OpenTanuki.Algebra.NaiveBounds
import Catalogue.BinaryExtensionFields

/-! For a monic polynomial `g` of degree `n` over the field `K` with two elements,
multiplication in `K[y]/(g)` has tensor rank at most `n²` over `K`: expanding both factors in the
basis `1, y, …, y^(n - 1)` writes the product with one multiplication for each pair of basis
elements. Irreducibility of `g` is not needed. -/

namespace BinaryExtensionFields.R009007

open OpenTanuki Catalogue Module

/-- For a polynomial `g` over the field `K` with two elements that is monic of degree
`n`, given by `g.degree ≤ n` and `g.coeff n = 1`, multiplication in `K[y]/(g)` has tensor rank at
most `n²` over `K`. -/
theorem main (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    haveI := Module.Finite.of_basis (BinaryExtensionFields.basis n g hdeg hcoeff)
    bilinearRank (binaryFieldMultiplication g) ≤ n ^ 2 := by
  have := Module.Finite.of_basis (BinaryExtensionFields.basis n g hdeg hcoeff)
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod 2) (A := BinaryExtensionFields g)
  rw [finrank_eq_of_basis (BinaryExtensionFields.basis n g hdeg hcoeff), ← pow_two] at h
  exact h

end BinaryExtensionFields.R009007
