import Mathlib.FieldTheory.Galois.Basic

/-! The catalogue properties of field extensions over their base field.
The degree of a finite extension is Mathlib's `Module.finrank`. -/

namespace Catalogue.Properties

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- A field extension is finite when its underlying vector space over the base field is finite
dimensional. -/
def IsFiniteExtension : Prop := FiniteDimensional F E

/-- A field extension is separable when every element has a separable minimal polynomial over the
base field and is algebraic over it. -/
def IsSeparableExtension : Prop := Algebra.IsSeparable F E

/-- A field extension is normal when it is algebraic and the minimal polynomial of each element
splits over the extension field. -/
def IsNormalExtension : Prop := Normal F E

/-- A field extension is Galois when it is both normal and separable. -/
def IsGaloisExtension : Prop := IsGalois F E

/-- A field extension is simple when one element generates the extension as a field over its
base field. -/
def IsSimpleExtension : Prop := ∃ a : E, IntermediateField.adjoin F ({a} : Set E) = ⊤

end Catalogue.Properties
