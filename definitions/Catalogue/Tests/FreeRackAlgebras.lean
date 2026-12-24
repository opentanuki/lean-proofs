import Catalogue.FreeRackAlgebras
import Catalogue.FreeQuandleAlgebras

/-! Checks of the definitions of the free racks, the free quandles, and their algebras against
the records O000652, O000653, O000654, and O000655, with values computed outside Lean by free
reduction of the words `w v⁻¹ b v` and `v⁻¹ u v`. -/

namespace Catalogue.Tests.FreeRackAlgebras

open Catalogue FreeGroup

/-- In `FR_1`, `(x_1, 1) ▷ (x_1, 1) = (x_1, x_1)` and `((x_1, 1) ▷ (x_1, 1)) ▷ (x_1, 1) =
(x_1, x_1²)`. -/
example : (⟨0, 1⟩ * ⟨0, 1⟩ : FreeRacks 1) = ⟨0, of 0⟩ ∧
    ((⟨0, 1⟩ * ⟨0, 1⟩) * ⟨0, 1⟩ : FreeRacks 1) = ⟨0, of 0 * of 0⟩ := by
  decide

/-- In `FR_2`, `(x_1, x_2) ▷ (x_2, x_1⁻¹) = (x_1, x_2 x_1 x_2 x_1⁻¹)`. -/
example : (⟨0, of 1⟩ * ⟨1, (of 0)⁻¹⟩ : FreeRacks 2) = ⟨0, of 1 * of 0 * of 1 * (of 0)⁻¹⟩ := by
  decide

/-- In `FQ_2`, `x_1 ▷ x_2 = x_2⁻¹ x_1 x_2` and `(x_1 ▷ x_2) ▷ x_2 = x_2⁻² x_1 x_2²`. -/
example : FreeQuandles.val (FreeQuandles.conj 0 1 * FreeQuandles.conj 1 1 : FreeQuandles 2) =
      (of 1)⁻¹ * of 0 * of 1 ∧
    FreeQuandles.val ((FreeQuandles.conj 0 1 * FreeQuandles.conj 1 1) * FreeQuandles.conj 1 1 :
      FreeQuandles 2) = (of 1)⁻¹ * (of 1)⁻¹ * of 0 * of 1 * of 1 := by
  decide

end Catalogue.Tests.FreeRackAlgebras
