import OpenTanuki.Standard.Quotient

/-! The Alder–Strassen bound for finite field extensions: for a finite field `K` and a monic
irreducible polynomial `g` of degree `n` over `K`, multiplication in `K[y]/(g)` has tensor rank
at least `2n − 1` over `K`. -/

namespace FiniteFieldExtensions.AlderStrassen

open OpenTanuki Polynomial

/-- For a finite field `K` and a monic irreducible `g` of degree `n`, multiplication in `K[y]/(g)`
in the basis `1, y, …, yⁿ⁻¹` has tensor rank at least `2n − 1` over `K`. -/
theorem main (K : Type*) [Field K] [Finite K] (n : ℕ) (g : K[X]) (hg : g.Monic)
    (hirr : Irreducible g) (hdeg : g.natDegree = n) :
    (2 * n - 1 : ℤ) ≤ tensorRank (quotientTensor g hg) := by
  have h := quotientTensor_alderStrassen_irreducible g hg hirr
  omega

end FiniteFieldExtensions.AlderStrassen
