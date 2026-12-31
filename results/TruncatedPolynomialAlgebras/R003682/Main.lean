import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.NaiveBounds

namespace TruncatedPolynomialAlgebras.R003682
open OpenTanuki Catalogue

/-! In the basis `1, x, …, x^(n-1)` of `R[x]/(x^n)` the product `x^i x^j` vanishes for
`i + j ≥ n`, so one product for each of the `n(n+1)/2` pairs with `i + j < n` suffices. -/

/-- The pairs `(i, j)` with `i + j < n` number `n(n+1)/2`. -/
theorem card_pairs (n : ℕ) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (p.1 : ℕ) + p.2 < n)).card : ℚ) =
      (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin n, (∑ j : Fin n, if (i : ℕ) + (j : ℕ) < n then 1 else 0) = n - (i : ℕ) := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) + j < n then 1 else 0) n,
      Finset.sum_boole]
    rw [show (Finset.range n).filter (fun j => (i : ℕ) + j < n) = Finset.range (n - i) by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    Fin.sum_univ_eq_sum_range (fun i => n - i) n, ← Finset.sum_range_reflect]
  rw [Finset.sum_congr rfl fun i hi => show n - (n - 1 - i) = i + 1 by
    rw [Finset.mem_range] at hi; omega]
  push_cast
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem prod_eq_zero (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) (h : ¬ (i : ℕ) + j < n) :
    truncatedPolynomialMultiplication n R (TruncatedPolynomialAlgebras.basis n R i)
      (TruncatedPolynomialAlgebras.basis n R j) = 0 := by
  simp only [truncatedPolynomialMultiplication, LinearMap.mul_apply',
    TruncatedPolynomialAlgebras.basis, monicQuotientBasis_apply]
  rw [← pow_add, show (i : ℕ) + j = n + ((i : ℕ) + j - n) by omega, pow_add, ← AdjoinRoot.mk_X,
    ← map_pow, AdjoinRoot.mk_self, zero_mul]

theorem main (n : ℕ) (R : Type) [Field R] :
    ((OpenTanuki.bilinearRank (Catalogue.truncatedPolynomialMultiplication n R) : ℕ) : ℚ) ≤ (((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) := by
  classical
  have h := bilinearRank_le_card_support (TruncatedPolynomialAlgebras.basis n R)
    (TruncatedPolynomialAlgebras.basis n R) (f := truncatedPolynomialMultiplication n R)
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (p.1 : ℕ) + p.2 < n))
    (fun i j hij => prod_eq_zero n R i j (by simpa using hij))
  rw [← card_pairs]
  exact_mod_cast h

end TruncatedPolynomialAlgebras.R003682