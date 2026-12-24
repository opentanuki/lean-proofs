import Catalogue.FiniteFields
import Catalogue.Properties.Support.Rings
import Mathlib.FieldTheory.Perfect

/-! The properties of the finite fields `𝔽_q = 𝔽_p[y]/(g)` that the record O000952 asserts. The
record asks for a monic irreducible `g` of degree `r` over the prime field `𝔽_p`; each statement
says which of these conditions it uses.

* `𝔽_p[y]/(g)` is unital, associative, and commutative for every `g` (`isUnital`,
  `isAssociative`, `isCommutative`).
* For an irreducible `g`, `𝔽_p[y]/(g)` is a field (`isField`), finite (`isFiniteRing`), an integral
  domain (`isIntegralDomain`), simple (`isSimple`), and perfect, as every finite field is
  (`perfectField`).
* For a monic `g`, `𝔽_p[y]/(g)` is Frobenius over `𝔽_p`, with the linear form that takes the
  coefficient of `y^(r - 1)` (`isFrobenius`). -/

namespace Catalogue.FiniteFields

open Polynomial Properties

variable (p : ℕ) [Fact p.Prime]

/-- Let `p` be a prime and `g` a polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is unital, with
identity `1`. -/
theorem isUnital (g : (ZMod p)[X]) : Properties.IsUnital (FiniteFields p g) :=
  isUnital_of_mulOneClass

/-- Let `p` be a prime and `g` a polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is associative. -/
theorem isAssociative (g : (ZMod p)[X]) : IsAssociative (FiniteFields p g) :=
  isAssociative_of_semigroup

/-- Let `p` be a prime and `g` a polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is commutative. -/
theorem isCommutative (g : (ZMod p)[X]) : IsCommutative (FiniteFields p g) :=
  isCommutative_of_commMagma

/-- Let `p` be a prime and `g` an irreducible polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is a
field. -/
theorem isField {g : (ZMod p)[X]} (hg : Irreducible g) : Properties.IsField (FiniteFields p g) :=
  isField_adjoinRoot hg

/-- Let `p` be a prime and `g` a nonzero polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is finite, being
a vector space of dimension `deg g` over `𝔽_p`. -/
theorem isFiniteRing {g : (ZMod p)[X]} (hg : g ≠ 0) : IsFiniteRing (FiniteFields p g) := by
  have := (AdjoinRoot.powerBasis hg).finite
  exact Module.finite_of_finite (ZMod p)

/-- Let `p` be a prime and `g` an irreducible polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is an
integral domain. -/
theorem isIntegralDomain {g : (ZMod p)[X]} (hg : Irreducible g) :
    IsIntegralDomain (FiniteFields p g) := by
  have := Fact.mk hg
  exact ⟨isCommutative p g, inferInstanceAs (IsDomain (AdjoinRoot g))⟩

/-- Let `p` be a prime and `g` an irreducible polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is
simple. -/
theorem isSimple {g : (ZMod p)[X]} (hg : Irreducible g) : IsSimple (FiniteFields p g) :=
  (isField p hg).isSimple

/-- Let `p` be a prime and `g` an irreducible polynomial over `𝔽_p`, so that `𝔽_p[y]/(g)` is a
field. Then this field is perfect, as every finite field is. -/
theorem perfectField (g : (ZMod p)[X]) [Fact (Irreducible g)] : PerfectField (FiniteFields p g) :=
  have : Finite (FiniteFields p g) := isFiniteRing p (Fact.out : Irreducible g).ne_zero
  PerfectField.ofFinite

/-- Let `p` be a prime and `g` a monic polynomial over `𝔽_p`. Then `𝔽_p[y]/(g)` is Frobenius over
`𝔽_p`, with the linear form that takes the coefficient of `y^(deg g - 1)`. -/
theorem isFrobenius {g : (ZMod p)[X]} (hg : g.Monic) : IsFrobenius (ZMod p) (FiniteFields p g) :=
  isFrobenius_adjoinRoot hg

end Catalogue.FiniteFields
