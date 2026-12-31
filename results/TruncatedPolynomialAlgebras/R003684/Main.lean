import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.Properties.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Catalogue.StructuredMatMul
import Catalogue.Properties.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field `F`, multiplication in `F[x]/(x^2)` has tensor rank `3`: the three products `x₀y₀`, `x₀y₁`, `x₁y₀` compute it, and the algebra is local of dimension `2`, so the Alder-Strassen theorem gives at least `2 · 2 - 1`. -/

namespace TruncatedPolynomialAlgebras.R003684
open OpenTanuki Catalogue SparseDecomposition Module

/-- The structure tensor of `R[x]/(x^2)` in the basis `1, x, …, x^1` as an integer table. -/
def Tz : Tensor 2 2 2 ℤ := fun i j k => if (i : ℕ) + j = k then 1 else 0

/-- In the basis `1, x, …, x^(n-1)` of `R[x]/(x^n)`, the product of `x^i` and `x^j` is `x^(i+j)`
when `i + j < n` and `0` otherwise. -/
theorem structureTensor_truncated (R : Type) [CommRing R] (n : ℕ) (i j k : Fin n) :
    structureTensor (TruncatedPolynomialAlgebras.basis n R) i j k =
      ((if (i : ℕ) + j = k then 1 else 0 : ℤ) : R) := by
  rw [structureTensor_apply]
  simp only [TruncatedPolynomialAlgebras.basis, monicQuotientBasis_apply, ← pow_add]
  by_cases h : (i : ℕ) + j < n
  · rw [show AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) =
        monicQuotientBasis (Polynomial.X ^ n) n (Polynomial.degree_X_pow_le n)
          (Polynomial.coeff_X_pow_self n) ⟨(i : ℕ) + j, h⟩ by
        rw [monicQuotientBasis_apply], Basis.repr_self, Finsupp.single_apply]
    by_cases hk : (i : ℕ) + j = k
    · simp [hk]
    · simp [hk, Fin.ext_iff]
  · have hz : AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [hm, pow_add, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, zero_mul]
    have hk : (i : ℕ) + j ≠ k := fun e => h (e ▸ k.isLt)
    simp [hz, hk]

def termsPart0 : List (Term 2 2 2 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(0, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(1, 1)], [(0, 1)], [(1, 1)]⟩
]

def terms : List (Term 2 2 2 ℤ) :=
  termsPart0

/-- `1` times the integer tensor, listed slice by slice. -/
def target : Fin 2 → Slice 2 2 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * Tz i j o

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1

theorem length_terms : terms.length = 3 := by
  decide +kernel

theorem upper (R : Type) [Field R] :
    OpenTanuki.bilinearRank (Catalogue.truncatedPolynomialMultiplication 2 R) ≤ 3 := by
  have h := StructuredMatMul.tensorRank_le_of_check Tz 1 terms checked R (by simp)
  have e : (fun i j o => ((Tz i j o : ℤ) : R)) =
      structureTensor (TruncatedPolynomialAlgebras.basis 2 R) := by
    funext a b c
    exact (structureTensor_truncated R 2 a b c).symm
  rw [e, length_terms] at h
  exact (algebraRank_eq (TruncatedPolynomialAlgebras.basis 2 R)).trans_le h

theorem lower (R : Type) [Field R] :
    3 ≤ OpenTanuki.bilinearRank (Catalogue.truncatedPolynomialMultiplication 2 R) := by
  have : IsLocalRing (TruncatedPolynomialAlgebras 2 R) :=
    TruncatedPolynomialAlgebras.isLocal (by norm_num) R
  have h := algebraRank_alderStrassen_local R (TruncatedPolynomialAlgebras 2 R)
  rw [finrank_eq_of_basis (TruncatedPolynomialAlgebras.basis 2 R)] at h
  exact h

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearRank (Catalogue.truncatedPolynomialMultiplication 2 R) = 3 := by
  exact le_antisymm (upper R) (lower R)

end TruncatedPolynomialAlgebras.R003684