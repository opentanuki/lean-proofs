import Catalogue.Sl4LieAlgebra
import Catalogue.Properties.SpecialLinearLieAlgebras

/-! The properties of the Lie algebra `sl_4(F)` that the record O000302 asserts. The algebra is
`sl_n(F)` for `n = 4`, so each property is the case `n = 4` of the corresponding property of
`sl_n(F)` in `Catalogue.Properties.SpecialLinearLieAlgebras`.

* Over every field `F`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* Over every field in which `2 ≠ 0`, in particular over every field of characteristic zero,
  `sl_4(F)` is simple (`isSimpleLie`). -/

namespace Catalogue

open Properties

namespace Sl4LieAlgebra

/-- The bracket of `sl_4(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (F : Type*) [Field F] : IsLie (Sl4LieAlgebra F) :=
  SpecialLinearLieAlgebras.isLie 4 F

/-- The bracket of `sl_4(F)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (F : Type*) [Field F] : IsAnticommutative (Sl4LieAlgebra F) :=
  SpecialLinearLieAlgebras.isAnticommutative 4 F

/-- Over every field in which `2 ≠ 0`, in particular over every field of characteristic zero,
`sl_4(F)` is simple: its bracket is not zero, and its only ideals are `0` and `sl_4(F)`. -/
theorem isSimpleLie (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    IsSimpleLie F (Sl4LieAlgebra F) :=
  SpecialLinearLieAlgebras.isSimpleLie 4 (by norm_num) F h2
    (by rw [show ((4 : ℕ) : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)

end Sl4LieAlgebra

end Catalogue
