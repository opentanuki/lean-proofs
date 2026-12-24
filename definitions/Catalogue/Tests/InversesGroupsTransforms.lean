import Catalogue.NaturalMaps.InversesGroupsTransforms
import Catalogue.Support.PolynomialCrypto

/-! Checks of the inverse maps against their records: the generic element times the element whose
coordinates are the rational inverse has the coordinates of the identity. -/

namespace Catalogue.Tests.InversesGroupsTransforms

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The rational map of M003610 is a formal inverse for the product of O000009. -/
example (n : ℕ) (R : Type*) [Field R] :
    coordMul (ElementaryAbelian2GroupAlgebras.basis n R) (StraightLine.Division.RatFun (2 ^ n) R)
      (StraightLine.Division.vars (2 ^ n) R) (elementaryAbelian2GroupAlgebraInverse n R) =
      coordOne (ElementaryAbelian2GroupAlgebras.basis n R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003615 is a formal inverse for the product of O000124. -/
example (G : Type*) [Group G] [Fintype G] (R : Type*) [Field R] {N : ℕ} (e : G ≃ Fin N) :
    coordMul (GroupAlgebras.basis G R e) (StraightLine.Division.RatFun N R)
      (StraightLine.Division.vars N R) (groupAlgebraInverse G R e) =
      coordOne (GroupAlgebras.basis G R e) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003616 is a formal inverse for the product of O000125. -/
example (p : ℕ) [Fact p.Prime] (R : Type*) [Field R] :
    coordMul (GreenAlgebrasCyclicPrimeOrder.basis p R) (StraightLine.Division.RatFun p R)
      (StraightLine.Division.vars p R) (greenAlgebraInverseForCyclicGroupsOfPrimeOrder p R) =
      coordOne (GreenAlgebrasCyclicPrimeOrder.basis p R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003636 is a formal inverse for the product of O000356. -/
example (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)] (R : Type*) [Field R] :
    coordMul (FiniteAbelianGroupAlgebras.basis d n R) (StraightLine.Division.RatFun (∏ i, n i) R)
      (StraightLine.Division.vars (∏ i, n i) R) (finiteAbelianGroupAlgebraInverse d n R) =
      coordOne (FiniteAbelianGroupAlgebras.basis d n R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003637 is a formal inverse for the product of O000357. -/
example (n : ℕ) (R : Type*) [Field R] :
    coordMul (SymmetricGroupAlgebras.basis n R) (StraightLine.Division.RatFun n.factorial R)
      (StraightLine.Division.vars n.factorial R) (groupAlgebraInverseForTheSymmetricGroups n R) =
      coordOne (SymmetricGroupAlgebras.basis n R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003638 is a formal inverse for the product of O000358. -/
example (N : ℕ) [NeZero N] (R : Type*) [Field R] :
    coordMul (DihedralGroupAlgebras.basis N R) (StraightLine.Division.RatFun (2 * N) R)
      (StraightLine.Division.vars (2 * N) R) (groupAlgebraInverseForTheDihedralGroups N R) =
      coordOne (DihedralGroupAlgebras.basis N R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003639 is a formal inverse for the product of O000359. -/
example (R : Type*) [Field R] :
    coordMul (QuaternionGroupAlgebra.basis R) (StraightLine.Division.RatFun 8 R)
      (StraightLine.Division.vars 8 R) (groupAlgebraInverseForTheQuaternionGroup R) =
      coordOne (QuaternionGroupAlgebra.basis R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003640 is a formal inverse for the product of O000360. -/
example (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*) [Field R] {m : ℕ} (e : G ≃ Fin m) :
    coordMul (WreathProductGroupAlgebras.basis G n R e) (StraightLine.Division.RatFun (m ^ n * n.factorial) R)
      (StraightLine.Division.vars (m ^ n * n.factorial) R) (groupAlgebraInverseForWreathProducts G n R e) =
      coordOne (WreathProductGroupAlgebras.basis G n R e) _ :=
  coordMul_vars_inverseRational _

end Catalogue.Tests.InversesGroupsTransforms
