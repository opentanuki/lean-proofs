import Catalogue.Support.HopfQuiverLocal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Sym.Card

/-! The Beilinson algebras and their maps: O000267 (Beilinson algebras), M000517 (Multiplication of
the Beilinson algebras), M000820 (Beilinson algebra squaring), and M000821 (Beilinson algebra
commutator).

The quiver has the vertices `0, …, ℓ` and arrows `x_1^{(i)}, …, x_m^{(i)} : i → i + 1`, and the
algebra `B(ℓ, m)` over a field `F` is its path algebra modulo the commutativity relations, in which
the paths from `i` to `j ≥ i` are the monomials of degree `j - i` in `m` commuting variables. The
basis is ordered by `(i, j)` and then lexicographically, the monomial `x_1^{e_1} ⋯ x_m^{e_m}` being its
exponent vector `e` and the monomials of degree `k` listed from `x_1^k` down
(`BeilinsonAlgebras.monomials`, the reverse of Mathlib's `List.Nat.antidiagonalTuple`), so that the
basis element `(i, k, r)` is the `r`-th monomial of degree `k` as a path from `i` to `i + k`
(`indexEquiv`). There are `binom(m + k - 1, k)` monomials of degree `k` (`length_monomials`), and the
dimension `∑_i ∑_{k ≤ ℓ - i} binom(m + k - 1, k)` is `∑_{k=0}^{ℓ} (ℓ + 1 - k) binom(m + k - 1, k)`
(`dim_eq`). The product of the paths `(i, k, e)` and `(i + k, k', e')` is the path
`(i, k + k', e + e')`, and every other product of basis elements vanishes. No `Ring` instance is
given: associativity is not proved here. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace BeilinsonAlgebras

/-- The exponent vectors of the monomials of degree `k` in `m` variables, from `x_1^k` down in the
lexicographic order. -/
def monomials (m k : ℕ) : List (Fin m → ℕ) :=
  (List.Nat.antidiagonalTuple m k).reverse

/-- There are `binom(m + k - 1, k)` monomials of degree `k` in `m` variables. -/
theorem length_monomials (m k : ℕ) : (monomials m k).length = (m + k - 1).choose k := by
  rw [monomials, List.length_reverse]
  have h1 : (List.Nat.antidiagonalTuple m k).length = (Finset.Nat.antidiagonalTuple m k).card := rfl
  have h2 := Sym.card_sym_eq_choose (α := Fin m) k
  rw [Fintype.card_fin] at h2
  rw [h1, ← Fintype.card_coe, ← h2]
  refine Fintype.card_congr ((Equiv.subtypeEquivRight fun x => ?_).trans
    (Sym.equivNatSumOfFintype (Fin m) k).symm)
  exact Finset.Nat.mem_antidiagonalTuple

/-- The basis elements: `⟨i, ⟨k, r⟩⟩` is the `r`-th monomial of degree `k`, as a path from `i` to
`i + k`. -/
abbrev Index (ℓ m : ℕ) : Type :=
  Σ i : Fin (ℓ + 1), Σ k : Fin (ℓ + 1 - i), Fin ((m + k - 1).choose k)

/-- The dimension `∑_i ∑_{k ≤ ℓ - i} binom(m + k - 1, k)` is `∑_{k=0}^{ℓ} (ℓ + 1 - k) binom(m + k - 1, k)`. -/
theorem dim_eq (ℓ m : ℕ) : ∑ i : Fin (ℓ + 1), ∑ k : Fin (ℓ + 1 - i), (m + k - 1).choose k =
    ∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k := by
  simp only [Fin.sum_univ_eq_sum_range (fun k => (m + k - 1).choose k)]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range (ℓ + 1 - i), (m + k - 1).choose k)]
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_range_succ', show ℓ + 1 + 1 - 0 = ℓ + 1 + 1 by omega]
    have h : ∀ i ∈ range (ℓ + 1), ∑ k ∈ range (ℓ + 1 + 1 - (i + 1)), (m + k - 1).choose k =
        ∑ k ∈ range (ℓ + 1 - i), (m + k - 1).choose k := fun i _ => by
      rw [show ℓ + 1 + 1 - (i + 1) = ℓ + 1 - i by omega]
    rw [sum_congr rfl h, ih, sum_range_succ _ (ℓ + 1), sum_range_succ _ (ℓ + 1), ← add_assoc,
      ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun k hk => by
        have := mem_range.1 hk
        rw [show ℓ + 1 + 1 - k = (ℓ + 1 - k) + 1 by omega, add_mul, one_mul, add_comm]
    · simp

/-- The numbering of the basis: by the start `i`, then by the degree `k`, then by the monomial. -/
def indexEquiv (ℓ m : ℕ) :
    Fin (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k) ≃ Index ℓ m :=
  (finCongr (dim_eq ℓ m).symm).trans (finSigmaFinEquiv.symm.trans
    (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv.symm))

/-- The exponent vector of the monomial of the basis element `x`. -/
def exponent {ℓ m : ℕ} (x : Index ℓ m) : Fin m → ℕ :=
  (monomials m x.2.1).getD x.2.2 0

/-- The relation `IsProduct x y z` that the product of the paths `x` and `y` is `z`: `y` starts at
the end `i + k` of `x`, and `z` goes from the start of `x` with the degree `k + k'` and the product of
the monomials. -/
def IsProduct {ℓ m : ℕ} (x y z : Index ℓ m) : Prop :=
  (y.1 : ℕ) = x.1 + x.2.1 ∧ z.1 = x.1 ∧ (z.2.1 : ℕ) = x.2.1 + y.2.1 ∧
    exponent z = exponent x + exponent y

/-- Whether a path is the product of two others is decidable. -/
instance IsProduct.decidable {ℓ m : ℕ} (x y z : Index ℓ m) : Decidable (IsProduct x y z) := by
  unfold IsProduct; infer_instance

/-- The structure constants of `B(ℓ, m)` in the basis of paths: the product of two paths is `1`
times their product when `IsProduct` holds, and `0` otherwise. -/
def tensor (ℓ m : ℕ) (F : Type*) [Field F] :
    Tensor (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k)
      (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k)
      (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k) F :=
  numbered (indexEquiv ℓ m) (relTensor IsProduct fun _ _ => 1)

end BeilinsonAlgebras

/-- The Beilinson algebra `B(ℓ, m)` over a field `F`: the path algebra of the quiver with vertices
`0, …, ℓ` and `m` arrows from each vertex to the next modulo `x_a^{(i)} x_b^{(i+1)} = x_b^{(i)} x_a^{(i+1)}`,
with the basis of paths, the paths from `i` to `j` being the monomials of degree `j - i`. -/
abbrev BeilinsonAlgebras (ℓ m : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (BeilinsonAlgebras.tensor ℓ m F)

/-- The basis of paths of `B(ℓ, m)`, numbered by `BeilinsonAlgebras.indexEquiv`. -/
noncomputable def BeilinsonAlgebras.basis (ℓ m : ℕ) (F : Type*) [Field F] :
    Basis (Fin (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k)) F (BeilinsonAlgebras ℓ m F) :=
  StructAlg.basis

/-- The multiplication `(x, y) ↦ xy` of `B(ℓ, m)`. -/
noncomputable def beilinsonMultiplication (ℓ m : ℕ) (F : Type*) [Field F] :
    BeilinsonAlgebras ℓ m F →ₗ[F] BeilinsonAlgebras ℓ m F →ₗ[F] BeilinsonAlgebras ℓ m F :=
  LinearMap.mul F (BeilinsonAlgebras ℓ m F)

/-- Squaring `x ↦ xx` in `B(ℓ, m)`: the coordinates of the square in the basis of paths, as
polynomials in the coordinates of `x`. -/
noncomputable def beilinsonSquaring (ℓ m : ℕ) (F : Type*) [Field F] :
    Fin (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k) →
      MvPolynomial (Fin (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k)) F :=
  diagonalPolynomial (BeilinsonAlgebras.basis ℓ m F) (BeilinsonAlgebras.basis ℓ m F)
    (LinearMap.mul F (BeilinsonAlgebras ℓ m F))

/-- The commutator `(x, y) ↦ xy - yx` of `B(ℓ, m)`. -/
noncomputable def beilinsonCommutator (ℓ m : ℕ) (F : Type*) [Field F] :
    BeilinsonAlgebras ℓ m F →ₗ[F] BeilinsonAlgebras ℓ m F →ₗ[F] BeilinsonAlgebras ℓ m F :=
  LinearMap.mul F (BeilinsonAlgebras ℓ m F) - (LinearMap.mul F (BeilinsonAlgebras ℓ m F)).flip

end Catalogue
