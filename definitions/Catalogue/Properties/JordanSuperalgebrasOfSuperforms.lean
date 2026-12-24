import Catalogue.JordanSuperalgebrasOfSuperforms
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Jordan superalgebras `J(V, f)` of nondegenerate superforms that the record
O000238 asserts: `J(V, f)` is unital over every field and for all `m` and `n` (`isUnital`), with
identity the basis element `e`. -/

namespace Catalogue.JordanSuperalgebrasOfSuperforms

open Properties

/-- For all `m` and `n` and every field `F`, `J(V, f)` is unital, with identity `e`. -/
theorem isUnital (m n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (JordanSuperalgebrasOfSuperforms m n F) :=
  StructAlg.isUnital_of_tensor ⟨0, by omega⟩
    (fun j k => by simp only [tensor, ↓reduceIte, eq_comm])
    (fun i k => by
      simp only [tensor]
      by_cases hi : (i : ℕ) = 0
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [ite_eq_left hi, hi']
        simp only [eq_comm]
      · simp [hi, eq_comm])

end Catalogue.JordanSuperalgebrasOfSuperforms
