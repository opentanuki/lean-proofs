import Catalogue.TruncatedPolynomialAlgebrasOverFieldExtensions
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the truncated polynomial algebras `L[t]/(t^l)` over a field extension
`L := K[y]/(g)` that the record O000119 asserts.

* For every polynomial `g` over a field `K`, `L[t]/(t^l)` is a commutative ring, so it is unital,
  associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* For an irreducible `g`, `L` is a field, so `L[t]/(t^l)` is local for `l ≥ 1` (`isLocal`).
* For `g` of positive degree, `L` is not zero, so `L[t]/(t^l)` is not semisimple for `l ≥ 2`
  (`not_isSemisimple`), since the class of `t` is a nonzero nilpotent element. -/

namespace Catalogue

open Polynomial Properties

namespace TruncatedPolynomialAlgebrasOverFieldExtensions

/-- `L[t]/(t^l)` with `L := K[y]/(g)` is unital for every `l`, every field `K`, and every
polynomial `g`. -/
theorem isUnital (l : ℕ) (K : Type*) [Field K] (g : K[X]) :
    Properties.IsUnital (TruncatedPolynomialAlgebrasOverFieldExtensions l K g) :=
  isUnital_of_mulOneClass

/-- `L[t]/(t^l)` with `L := K[y]/(g)` is associative for every `l`, every field `K`, and every
polynomial `g`. -/
theorem isAssociative (l : ℕ) (K : Type*) [Field K] (g : K[X]) :
    Properties.IsAssociative (TruncatedPolynomialAlgebrasOverFieldExtensions l K g) :=
  isAssociative_of_semigroup

/-- `L[t]/(t^l)` with `L := K[y]/(g)` is commutative for every `l`, every field `K`, and every
polynomial `g`. -/
theorem isCommutative (l : ℕ) (K : Type*) [Field K] (g : K[X]) :
    Properties.IsCommutative (TruncatedPolynomialAlgebrasOverFieldExtensions l K g) :=
  isCommutative_of_commMagma

/-- `L[t]/(t^l)` with `L := K[y]/(g)` is local for `l ≥ 1`, every field `K`, and every irreducible
polynomial `g`. -/
theorem isLocal {l : ℕ} (hl : 1 ≤ l) (K : Type*) [Field K] {g : K[X]} (hg : Irreducible g) :
    Properties.IsLocal (TruncatedPolynomialAlgebrasOverFieldExtensions l K g) := by
  have := Fact.mk hg
  exact isLocal_adjoinRoot_X_pow hl

/-- `L[t]/(t^l)` with `L := K[y]/(g)` is not semisimple for `l ≥ 2`, every field `K`, and every
polynomial `g` of positive degree. -/
theorem not_isSemisimple {l : ℕ} (hl : 2 ≤ l) (K : Type*) [Field K] {g : K[X]}
    (hg : 0 < g.natDegree) :
    ¬Properties.IsSemisimple (TruncatedPolynomialAlgebrasOverFieldExtensions l K g) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hg)]
    exact_mod_cast hg.ne')
  exact not_isSemisimple_adjoinRoot_X_pow hl

end TruncatedPolynomialAlgebrasOverFieldExtensions

end Catalogue
