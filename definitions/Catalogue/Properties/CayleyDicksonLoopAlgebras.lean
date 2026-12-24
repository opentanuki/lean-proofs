import Catalogue.CayleyDicksonLoopAlgebras
import Catalogue.Properties.CayleyDicksonLoops

/-! The properties of the Cayley-Dickson loop algebras `R[Q_n]` that the record O000008 asserts.

* `R[Q_n]` is unital, with identity `[e_0]` (`isUnital`).
* Its basis elements multiply as the loop does, `[q][r] = [qr]`, so the identities of the loop
  hold for basis elements and hence, by bilinearity, for all elements: `R[Q_n]` is commutative for
  `n ≤ 1` and associative for `n ≤ 2` (`isCommutative`, `isAssociative`).
* Over a nonzero ring, distinct elements of the loop give distinct basis elements, so the
  witnesses in the loop show that `R[Q_n]` is not commutative for `n ≥ 2` and not associative for
  `n ≥ 3` (`not_isCommutative`, `not_isAssociative`). -/

namespace Catalogue

open OpenTanuki Properties CayleyDicksonLoops

namespace CayleyDicksonLoopAlgebras

/-- `R[Q_n]` is unital, with identity `[e_0]`, over every commutative ring. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (CayleyDicksonLoopAlgebras n R) :=
  ⟨⟨basis n R ⟨0, Nat.two_pow_pos (n + 1)⟩, fun x => ⟨basis_zero_mul n x, mul_basis_zero n x⟩⟩⟩

/-- Every basis element of `R[Q_n]` is `[q]` for an element `q` of the loop. -/
private theorem exists_toIndex {n : ℕ} (a : Fin (2 ^ (n + 1))) : ∃ q : CayleyDicksonLoops n,
    toIndex q = a :=
  ⟨ofIndex a, toIndex_ofIndex a⟩

/-- `R[Q_n]` is commutative for `n ≤ 1`, over every commutative ring. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (R : Type*) [CommRing R] :
    Properties.IsCommutative (CayleyDicksonLoopAlgebras n R) :=
  isCommutative_of_basis (basis n R) fun a c => by
    obtain ⟨q, rfl⟩ := exists_toIndex a
    obtain ⟨r, rfl⟩ := exists_toIndex c
    rw [basis_mul_basis, basis_mul_basis, isCommutative_iff.1 (CayleyDicksonLoops.isCommutative hn)]

/-- `R[Q_n]` is associative for `n ≤ 2`, over every commutative ring. -/
theorem isAssociative {n : ℕ} (hn : n ≤ 2) (R : Type*) [CommRing R] :
    Properties.IsAssociative (CayleyDicksonLoopAlgebras n R) :=
  isAssociative_of_basis (basis n R) fun a c e => by
    obtain ⟨q, rfl⟩ := exists_toIndex a
    obtain ⟨r, rfl⟩ := exists_toIndex c
    obtain ⟨s, rfl⟩ := exists_toIndex e
    rw [basis_mul_basis, basis_mul_basis, basis_mul_basis, basis_mul_basis,
      isAssociative_iff.1 (CayleyDicksonLoops.isAssociative hn)]

/-- Over a nonzero ring, distinct elements of the loop give distinct basis elements. -/
private theorem basis_toIndex_injective {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {q r : CayleyDicksonLoops n} (h : basis n R (toIndex q) = basis n R (toIndex r)) : q = r :=
  (indexEquiv n).injective ((basis n R).injective h)

/-- `R[Q_n]` is not commutative for `n ≥ 2`, over every nonzero commutative ring. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬Properties.IsCommutative (CayleyDicksonLoopAlgebras n R) := by
  intro h
  refine CayleyDicksonLoops.not_isCommutative hn (isCommutative_iff.2 fun q r => ?_)
  apply basis_toIndex_injective (R := R)
  rw [← basis_mul_basis, ← basis_mul_basis, isCommutative_iff.1 h]

/-- `R[Q_n]` is not associative for `n ≥ 3`, over every nonzero commutative ring. -/
theorem not_isAssociative {n : ℕ} (hn : 3 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬Properties.IsAssociative (CayleyDicksonLoopAlgebras n R) := by
  intro h
  refine CayleyDicksonLoops.not_isAssociative hn (isAssociative_iff.2 fun q r s => ?_)
  apply basis_toIndex_injective (R := R)
  rw [← basis_mul_basis, ← basis_mul_basis, ← basis_mul_basis, ← basis_mul_basis,
    isAssociative_iff.1 h]

end CayleyDicksonLoopAlgebras

end Catalogue
