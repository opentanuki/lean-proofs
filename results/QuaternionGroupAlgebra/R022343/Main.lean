import Catalogue.QuaternionGroupAlgebra
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace QuaternionGroupAlgebra.R022343
open OpenTanuki Catalogue
open Module

/-- A list of representatives that meets every conjugacy class bounds `k(G)`. -/
theorem card_conjClasses_le_of_reps {G : Type*} [Group G] [Finite G] {m : ℕ} (r : Fin m → G)
    (hr : ∀ g : G, ∃ i, ∃ c : G, c * r i * c⁻¹ = g) : Nat.card (ConjClasses G) ≤ m := by
  have hs : Function.Surjective fun i => ConjClasses.mk (r i) := by
    intro x
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨i, c, hc⟩ := hr g
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c, hc⟩)⟩
  simpa using Nat.card_le_card_of_surjective _ hs

theorem main (R : Type) [Field R] :
    11 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.quaternionGroupAlgebraMultiplication R)) := by
  have h : 2 * Nat.card (QuaternionGroup 2) - Nat.card (ConjClasses (QuaternionGroup 2)) ≤
      OpenTanuki.StraightLine.multiplicativeComplexity
        (OpenTanuki.bilinearPolynomials (Catalogue.quaternionGroupAlgebraMultiplication R)) :=
    two_mul_card_sub_le_multiplicativeComplexity_monoidAlgebra R _
  have hc := card_conjClasses_le_of_reps (G := QuaternionGroup 2)
    ![QuaternionGroup.a 0, QuaternionGroup.a 2, QuaternionGroup.a 1, QuaternionGroup.xa 0,
      QuaternionGroup.xa 1] (by decide)
  have hG : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  omega

end QuaternionGroupAlgebra.R022343