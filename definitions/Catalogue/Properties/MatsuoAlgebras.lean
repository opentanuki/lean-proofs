import Catalogue.MatsuoAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Matsuo algebras `M_η(Γ)` that the record O000223 asserts: `M_η(Γ)` is
commutative for every partial linear space `Γ` with three points on each line, every field in which
`2` is invertible, and every `η` (`isCommutative`), since the defining products are symmetric in
the two factors. -/

namespace Catalogue.MatsuoAlgebras

open Properties

/-- For every partial linear space `Γ` with three points on each line, such as a Fischer space,
every field `F` in which `2` is invertible, and every `η ∈ F`, the Matsuo algebra `M_η(Γ)` is
commutative. -/
theorem isCommutative {d : ℕ} (Γ : PointLineSpace d) (F : Type*) [Field F] [Invertible (2 : F)]
    (η : F) : IsCommutative (MatsuoAlgebras Γ F η) :=
  StructAlg.isCommutative_iff_tensor.2 fun p q r => by
    by_cases h : p = q
    · subst h; rfl
    · simp only [tensor, ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [Finset.filter_congr (p := fun l => q ∈ l ∧ p ∈ l) (q := fun l => p ∈ l ∧ q ∈ l)
          (fun l _ => and_comm)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : (r ∈ l ∧ r ≠ q ∧ r ≠ p) ↔ (r ∈ l ∧ r ≠ p ∧ r ≠ q) := by tauto
      simp only [e]
      ring

end Catalogue.MatsuoAlgebras
