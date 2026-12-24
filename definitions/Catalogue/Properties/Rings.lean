import Catalogue.Properties.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-! The catalogue properties of rings. Commutativity, the field property, locality, simplicity,
semisimplicity, and the Frobenius property use the existing catalogue predicates. Artinian,
Noetherian, and Dedekind rings use Mathlib's predicates directly, and the characteristic is
Mathlib's `ringChar`. -/

namespace Catalogue.Properties

/-- An integral domain is a commutative nontrivial ring with no zero divisors. -/
def IsIntegralDomain (R : Type*) [Ring R] : Prop := IsCommutative R ∧ IsDomain R

/-- A ring is a division ring when its operations extend to a Mathlib `DivisionRing` structure. -/
def IsDivisionRing (R : Type*) [Ring R] : Prop :=
  ∃ D : DivisionRing R, D.toRing = ‹Ring R›

/-- A reduced ring has no nonzero nilpotent elements. -/
def IsReducedRing (R : Type*) [Ring R] : Prop := IsReduced R

/-- A principal ideal domain is an integral domain in which every ideal is principal. -/
def IsPrincipalIdealDomain (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧ IsPrincipalIdealRing R

/-- A unique factorization domain is an integral domain in which each nonzero nonunit factors
uniquely into irreducibles up to order and unit factors. -/
def IsUniqueFactorizationDomain (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧ UniqueFactorizationMonoid R

/-- A commutative ring is Euclidean when it admits a Mathlib `EuclideanDomain` structure extending
its ring operations, with a well-founded relation for Euclidean division. -/
def IsEuclideanDomain (R : Type*) [CommRing R] : Prop :=
  ∃ D : EuclideanDomain R, D.toCommRing = ‹CommRing R›

/-- A ring is finite when its underlying type is finite. -/
def IsFiniteRing (R : Type*) [Ring R] : Prop := Finite R

end Catalogue.Properties
