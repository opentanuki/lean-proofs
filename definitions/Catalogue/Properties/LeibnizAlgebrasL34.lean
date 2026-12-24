import Catalogue.LeibnizAlgebrasL34
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Leibniz algebras `L³₄(α)` that the record O000247 asserts: `L³₄(α)` is not
anticommutative, in the sense `xx = 0`, over every field and for every `α`
(`not_isAnticommutative`), since `e_3 e_3 = e_1`. -/

namespace Catalogue.LeibnizAlgebrasL34

open Properties Nonassoc

/-- For every field `F` and every `α ∈ F`, `L³₄(α)` is not anticommutative: the square
`e_3 e_3 = e_1` is not zero. -/
theorem not_isAnticommutative (F : Type*) [Field F] (α : F) :
    ¬IsAnticommutative (LeibnizAlgebrasL34 F α) :=
  not_isAnticommutative_of_tensor 2 0 (by simp [tensor])

end Catalogue.LeibnizAlgebrasL34
