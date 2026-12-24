import Catalogue.OddDimensionalOrthogonalGroupAlgebras
import Catalogue.Properties.Support.UnprovedSimpleGroupsClassical
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the Chevalley groups `B_n(q) = Ω_{2n+1}(q)` that the record O000503 asserts
and that follow from two Siegel transformations that do not commute, and the corresponding claim of
the group algebras (record O000547).

* For `n ≥ 2` and every field `K`, the coordinate pairs `(x_1, y_1)` and `(x_2, y_2)` are hyperbolic
  pairs of `Q(x) = x_0^2 + x_1 y_1 + ⋯ + x_n y_n` (`isHyperbolicPair`), so the Siegel
  transformations `ρ_{e_{x_1}, e_{x_2}}` and `ρ_{e_{y_1}, e_{y_2}}` do not commute: `B_n(K)` is not
  abelian (`not_isCommutative`) and not cyclic (`not_isCyclicGroup`), and its group algebra over a
  nonzero commutative ring is not commutative (`groupAlgebra_not_isCommutative`). -/

namespace Catalogue.OddDimensionalOrthogonalGroups

open Catalogue.Properties Catalogue.SimpleGroupsLieType Catalogue.Properties.UnprovedSimpleGroups
open GroupAndRepresentationAlgebras

variable {n : ℕ} {K : Type*} [Field K]

/-- The polar form of `x_0^2 + x_1 y_1 + ⋯ + x_n y_n`. -/
theorem polar_form (u v : Unit ⊕ (Fin n ⊕ Fin n) → K) :
    polar (form n K) u v = 2 * u (Sum.inl ()) * v (Sum.inl ()) +
      ∑ i, (u (Sum.inr (Sum.inl i)) * v (Sum.inr (Sum.inr i)) +
        v (Sum.inr (Sum.inl i)) * u (Sum.inr (Sum.inr i))) := by
  simp only [polar, form, Pi.add_apply]
  rw [← sub_sub, add_sq]
  have : ∀ i, (u (Sum.inr (Sum.inl i)) + v (Sum.inr (Sum.inl i))) *
      (u (Sum.inr (Sum.inr i)) + v (Sum.inr (Sum.inr i))) =
      u (Sum.inr (Sum.inl i)) * u (Sum.inr (Sum.inr i)) +
        v (Sum.inr (Sum.inl i)) * v (Sum.inr (Sum.inr i)) +
        (u (Sum.inr (Sum.inl i)) * v (Sum.inr (Sum.inr i)) +
          v (Sum.inr (Sum.inl i)) * u (Sum.inr (Sum.inr i))) := fun i => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

/-- For every `i`, the coordinates `x_i` and `y_i` form a hyperbolic pair of
`x_0^2 + x_1 y_1 + ⋯ + x_n y_n`. -/
theorem isHyperbolicPair (i : Fin n) :
    Siegel.IsHyperbolicPair (form n K) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr i)) where
  polar_p j := by
    rw [polar_form]
    rcases j with _ | j | j <;> simp [Pi.single_apply, eq_comm]
  polar_q j := by
    rw [polar_form]
    rcases j with _ | j | j <;> simp [Pi.single_apply, eq_comm]
  sq_p := by simp [form, Pi.single_apply]
  sq_q := by simp [form, Pi.single_apply]

/-- Let `n ≥ 2` and let `K` be a field. Then `B_n(K)` has two elements that do not commute. -/
theorem exists_mul_ne (hn : 2 ≤ n) : ∃ g h : OddDimensionalOrthogonalGroups n K, g * h ≠ h * g :=
  Siegel.exists_mul_ne_of_two_pairs (form n K) (isHyperbolicPair ⟨0, by omega⟩)
    (isHyperbolicPair ⟨1, by omega⟩) (by simp)

/-- Let `n ≥ 2` and let `K` be a field. Then `B_n(K)` is not abelian. -/
theorem not_isCommutative (hn : 2 ≤ n) : ¬ IsCommutative (OddDimensionalOrthogonalGroups n K) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (K := K) hn
  exact SimpleGroups.not_isCommutative_of_mul_ne hgh

/-- Let `n ≥ 2` and let `K` be a field. Then `B_n(K)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 2 ≤ n) : ¬ IsCyclicGroup (OddDimensionalOrthogonalGroups n K) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative hn)

/-- Let `n ≥ 2`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group
algebra `R[B_n(K)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (OddDimensionalOrthogonalGroupAlgebras n K R) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (K := K) hn
  exact monoidAlgebra_not_isCommutative R _ hgh

end Catalogue.OddDimensionalOrthogonalGroups
