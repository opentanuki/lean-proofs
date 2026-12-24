import Catalogue.Su2LieAlgebra
import Catalogue.Properties.So3LieAlgebra

/-! The properties of the Lie algebra `su(2)` that the record O000322 asserts, over every field `F`,
the record's `ℝ` among them. The algebra `su(2)` over `F` has the structure constants of `so(3)_F`,
the Levi-Civita symbol, so it is the same Lie algebra, and each property is the corresponding
property of `so(3)_F` in `Catalogue.Properties.So3LieAlgebra`.

* The bracket is a Lie bracket (`isLie`), and it is alternating (`isAnticommutative`).
* `su(2)` is not nilpotent (`not_isNilpotentLie`), since `[u_1, [u_1, u_2]] = -u_2`.
* `su(2)` is simple (`isSimpleLie`) and hence semisimple (`isSemisimpleLie`). -/

namespace Catalogue

open Properties

namespace Su2LieAlgebra

/-- The bracket of `su(2)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (F : Type*) [Field F] : IsLie (Su2LieAlgebra F) :=
  So3LieAlgebra.isLie F

/-- The bracket of `su(2)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (F : Type*) [Field F] : IsAnticommutative (Su2LieAlgebra F) :=
  So3LieAlgebra.isAnticommutative F

/-- `su(2)` is not nilpotent: `[u_1, [u_1, u_2]] = -u_2`. -/
theorem not_isNilpotentLie (F : Type*) [Field F] : ¬ IsNilpotentLie (Su2LieAlgebra F) :=
  So3LieAlgebra.not_isNilpotentLie F

/-- `su(2)` is simple: its bracket is not zero, and its only ideals are `0` and `su(2)`. -/
theorem isSimpleLie (F : Type*) [Field F] : IsSimpleLie F (Su2LieAlgebra F) :=
  So3LieAlgebra.isSimpleLie F

/-- `su(2)` is semisimple, since it is simple. -/
theorem isSemisimpleLie (F : Type*) [Field F] : IsSemisimpleLie F (Su2LieAlgebra F) :=
  So3LieAlgebra.isSemisimpleLie F

end Su2LieAlgebra

end Catalogue
