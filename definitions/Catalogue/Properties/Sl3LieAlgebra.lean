import Catalogue.Sl3LieAlgebra
import Catalogue.Properties.SpecialLinearLieAlgebras

/-! The properties of the Lie algebra `sl_3(F)` that the record O000301 asserts. The algebra is
`sl_n(F)` for `n = 3`, so each property is the case `n = 3` of the corresponding property of
`sl_n(F)` in `Catalogue.Properties.SpecialLinearLieAlgebras`.

* Over every field `F`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* Over every field in which `2 ≠ 0` and `3 ≠ 0`, in particular over every field of characteristic
  zero, `sl_3(F)` is simple (`isSimpleLie`). -/

namespace Catalogue

open Properties

namespace Sl3LieAlgebra

/-- The bracket of `sl_3(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (F : Type*) [Field F] : IsLie (Sl3LieAlgebra F) :=
  SpecialLinearLieAlgebras.isLie 3 F

/-- The bracket of `sl_3(F)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (F : Type*) [Field F] : IsAnticommutative (Sl3LieAlgebra F) :=
  SpecialLinearLieAlgebras.isAnticommutative 3 F

/-- Over every field in which `2 ≠ 0` and `3 ≠ 0`, in particular over every field of characteristic
zero, `sl_3(F)` is simple: its bracket is not zero, and its only ideals are `0` and `sl_3(F)`. -/
theorem isSimpleLie (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    IsSimpleLie F (Sl3LieAlgebra F) :=
  SpecialLinearLieAlgebras.isSimpleLie 3 (by norm_num) F h2 (by exact_mod_cast h3)

end Sl3LieAlgebra

end Catalogue
