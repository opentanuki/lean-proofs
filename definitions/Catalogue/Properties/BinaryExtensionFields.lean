import Catalogue.BinaryExtensionFields
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the binary fields `K[y]/(g)` over the field `K` with two elements that the
record O000378 asserts.

* For every polynomial `g` over `K`, `K[y]/(g)` is a commutative ring, so it is unital,
  associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* For an irreducible `g`, `K[y]/(g)` is a field (`isField`), hence simple (`isSimple`). -/

namespace Catalogue

open Polynomial Properties

namespace BinaryExtensionFields

/-- `K[y]/(g)` over the field `K` with two elements is unital for every polynomial `g`. -/
theorem isUnital (g : (ZMod 2)[X]) : Properties.IsUnital (BinaryExtensionFields g) :=
  isUnital_of_mulOneClass

/-- `K[y]/(g)` over the field `K` with two elements is associative for every polynomial `g`. -/
theorem isAssociative (g : (ZMod 2)[X]) : Properties.IsAssociative (BinaryExtensionFields g) :=
  isAssociative_of_semigroup

/-- `K[y]/(g)` over the field `K` with two elements is commutative for every polynomial `g`. -/
theorem isCommutative (g : (ZMod 2)[X]) : Properties.IsCommutative (BinaryExtensionFields g) :=
  isCommutative_of_commMagma

/-- `K[y]/(g)` over the field `K` with two elements is a field for every irreducible polynomial
`g`. -/
theorem isField {g : (ZMod 2)[X]} (hg : Irreducible g) :
    Properties.IsField (BinaryExtensionFields g) :=
  isField_adjoinRoot hg

/-- `K[y]/(g)` over the field `K` with two elements is simple for every irreducible polynomial
`g`. -/
theorem isSimple {g : (ZMod 2)[X]} (hg : Irreducible g) :
    Properties.IsSimple (BinaryExtensionFields g) :=
  (isField hg).isSimple

end BinaryExtensionFields

end Catalogue
