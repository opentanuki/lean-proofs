import OpenTanuki.Standard.Quotient

/-! The Alder–Strassen bound for the local algebra `F[x]/(xⁿ)`: truncated polynomial
multiplication of length `n` has tensor rank at least `2n − 1` over every field `F`. -/

namespace TruncatedPolynomialAlgebras.AlderStrassen

open OpenTanuki Polynomial

/-- For `n ≥ 1`, the only monic irreducible divisor of `xⁿ` is `x`. -/
private theorem card_irreducible_dvd_X_pow (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g ∣ X ^ n} = 1 := by
  have key (g : F[X]) (hg : g.Monic) (hirr : Irreducible g) (hd : g ∣ X ^ n) : g = X :=
    eq_of_monic_of_associated hg monic_X
      (hirr.associated_of_dvd irreducible_X (hirr.prime.dvd_of_dvd_pow hd))
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun g h => Subtype.ext ((key g.1 g.2.1 g.2.2.1 g.2.2.2).trans
      (key h.1 h.2.1 h.2.2.1 h.2.2.2).symm)⟩,
    ⟨⟨X, monic_X, irreducible_X, dvd_pow_self X hn.ne'⟩⟩⟩

/-- Over every field `F`, multiplication in `F[x]/(xⁿ)` in the monomial basis has tensor rank at
least `2n − 1`. -/
theorem main (F : Type*) [Field F] (n : ℕ) :
    (2 * n - 1 : ℤ) ≤ tensorRank (quotientTensor (X ^ n : F[X]) (monic_X_pow n)) := by
  have hd : (X ^ n : F[X]).natDegree = n := natDegree_X_pow n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := Nat.cast_nonneg (α := ℤ) (tensorRank (quotientTensor (X ^ 0 : F[X]) (monic_X_pow 0)))
    omega
  · have h := quotientTensor_alderStrassen (X ^ n : F[X]) (monic_X_pow n)
    rw [card_irreducible_dvd_X_pow F hn] at h
    omega

end TruncatedPolynomialAlgebras.AlderStrassen
