import Catalogue.DihedralQuandleAlgebras
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the dihedral quandles and their algebras against the records
O000650 and O000651, with values computed outside Lean from `x ▷ y = 2y - x` modulo `5`. -/

namespace Catalogue.Tests.DihedralQuandleAlgebras

open Catalogue DihedralQuandles

/-- Four products in `Dih_5`: `1 ▷ 3 = 0`, `4 ▷ 0 = 1`, `2 ▷ 2 = 2`, `0 ▷ 4 = 3`. -/
example : (mk 1 * mk 3 : DihedralQuandles 5) = mk 0 ∧ (mk 4 * mk 0 : DihedralQuandles 5) = mk 1 ∧
    (mk 2 * mk 2 : DihedralQuandles 5) = mk 2 ∧ (mk 0 * mk 4 : DihedralQuandles 5) = mk 3 := by
  decide

/-- In `ℚ[Dih_5]` the basis elements multiply as `e_1 e_3 = e_0`. -/
example : DihedralQuandleAlgebras.basis 5 ℚ 1 * DihedralQuandleAlgebras.basis 5 ℚ 3 =
    DihedralQuandleAlgebras.basis 5 ℚ 0 := by
  rw [DihedralQuandleAlgebras.basis, OpenTanuki.Structures.MagmaAlgebra.basis_mul_basis]
  congr 1

end Catalogue.Tests.DihedralQuandleAlgebras
