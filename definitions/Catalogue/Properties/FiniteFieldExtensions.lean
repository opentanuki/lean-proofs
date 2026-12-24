import Catalogue.FiniteFieldExtensions
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the finite field extensions `K[y]/(g)` that the record O000118 asserts.

* For every polynomial `g` over a finite field `K`, `K[y]/(g)` is a commutative ring, so it is
  unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* For an irreducible `g`, `K[y]/(g)` is a field (`isField`), hence simple (`isSimple`). -/

namespace Catalogue

open Polynomial Properties

namespace FiniteFieldExtensions

/-- `K[y]/(g)` is unital for every finite field `K` and every polynomial `g`. -/
theorem isUnital (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    Properties.IsUnital (FiniteFieldExtensions K g) :=
  isUnital_of_mulOneClass

/-- `K[y]/(g)` is associative for every finite field `K` and every polynomial `g`. -/
theorem isAssociative (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    Properties.IsAssociative (FiniteFieldExtensions K g) :=
  isAssociative_of_semigroup

/-- `K[y]/(g)` is commutative for every finite field `K` and every polynomial `g`. -/
theorem isCommutative (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    Properties.IsCommutative (FiniteFieldExtensions K g) :=
  isCommutative_of_commMagma

/-- `K[y]/(g)` is a field for every finite field `K` and every irreducible polynomial `g`. -/
theorem isField (K : Type*) [Field K] [Fintype K] {g : K[X]} (hg : Irreducible g) :
    Properties.IsField (FiniteFieldExtensions K g) :=
  isField_adjoinRoot hg

/-- `K[y]/(g)` is simple for every finite field `K` and every irreducible polynomial `g`. -/
theorem isSimple (K : Type*) [Field K] [Fintype K] {g : K[X]} (hg : Irreducible g) :
    Properties.IsSimple (FiniteFieldExtensions K g) :=
  (isField K hg).isSimple

end FiniteFieldExtensions

end Catalogue
