import Catalogue.Sl2LieAlgebra
import Catalogue.Properties.SpecialLinearLieAlgebras

/-! The properties of the Lie algebra `sl_2(F)` that the record O000300 asserts. The algebra is
`sl_n(F)` for `n = 2`, so each property is the case `n = 2` of the corresponding property of
`sl_n(F)` in `Catalogue.Properties.SpecialLinearLieAlgebras`.

* Over every field `F`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* Over every field in which `2 ≠ 0`, in particular over every field of characteristic zero,
  `sl_2(F)` is simple (`isSimpleLie`). -/

namespace Catalogue

open Properties

namespace Sl2LieAlgebra

/-- The bracket of `sl_2(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (F : Type*) [Field F] : IsLie (Sl2LieAlgebra F) :=
  SpecialLinearLieAlgebras.isLie 2 F

/-- The bracket of `sl_2(F)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (F : Type*) [Field F] : IsAnticommutative (Sl2LieAlgebra F) :=
  SpecialLinearLieAlgebras.isAnticommutative 2 F

/-- Over every field in which `2 ≠ 0`, in particular over every field of characteristic zero,
`sl_2(F)` is simple: its bracket is not zero, and its only ideals are `0` and `sl_2(F)`. -/
theorem isSimpleLie (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    IsSimpleLie F (Sl2LieAlgebra F) :=
  SpecialLinearLieAlgebras.isSimpleLie 2 (by norm_num) F h2 (by exact_mod_cast h2)

end Sl2LieAlgebra

end Catalogue
