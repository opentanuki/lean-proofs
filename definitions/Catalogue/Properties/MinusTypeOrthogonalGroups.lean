import Catalogue.MinusTypeOrthogonalGroupAlgebras
import Catalogue.Properties.Support.UnprovedSimpleGroupsClassical
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the Steinberg groups `²D_n(q²) = PΩ⁻_{2n}(q)` that the record O000512 asserts
and that follow from Siegel transformations whose images modulo the center do not commute, and the
corresponding claim of the group algebras (record O000556).

* For every `i < n - 1`, the coordinates `x_i` and `y_i` form a hyperbolic pair of
  `Q⁻(x) = x_1 y_1 + ⋯ + x_{n-1} y_{n-1} + z_1^2 + z_1 z_2 + a z_2^2`, for every `a ∈ K`
  (`isHyperbolicPair`). For `n ≥ 4`, three such pairs give Siegel transformations whose images in
  `PΩ⁻_{2n}(K)` do not commute, so `²D_n(K)` is not abelian (`not_isCommutative`) and not cyclic
  (`not_isCyclicGroup`), and its group algebra over a nonzero commutative ring is not commutative
  (`groupAlgebra_not_isCommutative`). These statements hold for every coefficient `a`. * The Siegel transformations of coordinates of three hyperbolic pairs (`threePairs`) are
  commutators of two of their kind and not all central, so `²D_n(K)` is not solvable
  (`not_isSolvableGroup`) and not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.MinusTypeOrthogonalGroups

open Catalogue.Properties Catalogue.SimpleGroupsLieType Catalogue.Properties.UnprovedSimpleGroups
open GroupAndRepresentationAlgebras

variable {n : ℕ} {K : Type*} [Field K] {a : K}

/-- The polar form of `x_1 y_1 + ⋯ + x_{n-1} y_{n-1} + z_1^2 + z_1 z_2 + a z_2^2`. -/
theorem polar_form (u v : (Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2 → K) :
    polar (form n K a) u v =
      (∑ i, (u (Sum.inl (Sum.inl i)) * v (Sum.inl (Sum.inr i)) +
        v (Sum.inl (Sum.inl i)) * u (Sum.inl (Sum.inr i)))) +
      (2 * u (Sum.inr 0) * v (Sum.inr 0) + u (Sum.inr 0) * v (Sum.inr 1) +
        v (Sum.inr 0) * u (Sum.inr 1) + 2 * a * u (Sum.inr 1) * v (Sum.inr 1)) := by
  simp only [polar, form, Pi.add_apply]
  have : ∀ i, (u (Sum.inl (Sum.inl i)) + v (Sum.inl (Sum.inl i))) *
      (u (Sum.inl (Sum.inr i)) + v (Sum.inl (Sum.inr i))) =
      u (Sum.inl (Sum.inl i)) * u (Sum.inl (Sum.inr i)) +
        v (Sum.inl (Sum.inl i)) * v (Sum.inl (Sum.inr i)) +
        (u (Sum.inl (Sum.inl i)) * v (Sum.inl (Sum.inr i)) +
          v (Sum.inl (Sum.inl i)) * u (Sum.inl (Sum.inr i))) := fun i => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

/-- For every `i`, the coordinates `x_i` and `y_i` form a hyperbolic pair of
`x_1 y_1 + ⋯ + x_{n-1} y_{n-1} + z_1^2 + z_1 z_2 + a z_2^2`. -/
theorem isHyperbolicPair (i : Fin (n - 1)) :
    Siegel.IsHyperbolicPair (form n K a) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr i)) where
  polar_p j := by
    rw [polar_form]
    rcases j with (j | j) | j <;> simp [Pi.single_apply, eq_comm]
  polar_q j := by
    rw [polar_form]
    rcases j with (j | j) | j <;> simp [Pi.single_apply, eq_comm]
  sq_p := by simp [form, Pi.single_apply]
  sq_q := by simp [form, Pi.single_apply]

/-- Let `n ≥ 4`, let `K` be a field, and let `a ∈ K`. Then `²D_n(K)` has two elements that do not
commute. -/
theorem exists_mul_ne (hn : 4 ≤ n) : ∃ g h : MinusTypeOrthogonalGroups n K a, g * h ≠ h * g :=
  Siegel.exists_mul_ne_mod_center_of_three_pairs (form n K a) (isHyperbolicPair ⟨0, by omega⟩)
    (isHyperbolicPair ⟨1, by omega⟩) (isHyperbolicPair ⟨2, by omega⟩) (by simp)

/-- Let `n ≥ 4`, let `K` be a field, and let `a ∈ K`. Then `²D_n(K)` is not abelian. -/
theorem not_isCommutative (hn : 4 ≤ n) : ¬ IsCommutative (MinusTypeOrthogonalGroups n K a) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (K := K) (a := a) hn
  exact SimpleGroups.not_isCommutative_of_mul_ne hgh

/-- Let `n ≥ 4`, let `K` be a field, and let `a ∈ K`. Then `²D_n(K)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 4 ≤ n) : ¬ IsCyclicGroup (MinusTypeOrthogonalGroups n K a) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative hn)

/-- Let `n ≥ 4`, let `K` be a field, let `a ∈ K`, and let `R` be a nonzero commutative ring. Then
the group algebra `R[²D_n(K)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (hn : 4 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (MinusTypeOrthogonalGroupAlgebras n K a R) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (K := K) (a := a) hn
  exact monoidAlgebra_not_isCommutative R _ hgh

/-- The three hyperbolic pairs of coordinates `(x_1, y_1)`, `(x_2, y_2)`, `(x_3, y_3)`. -/
theorem threePairs (hn : 4 ≤ n) : Siegel.ThreePairs (form n K a)
    (fun i s => if s then (Sum.inl ∘ Sum.inl) (Fin.castLE (by omega) i) else (Sum.inl ∘ Sum.inr) (Fin.castLE (by omega) i)) where
  inj := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    cases s <;> cases t <;> simp_all [Fin.ext_iff]
  polar i s j := by
    cases s
    · simpa using (isHyperbolicPair (K := K) (a := a) (Fin.castLE (by omega) i)).polar_q j
    · simpa using (isHyperbolicPair (K := K) (a := a) (Fin.castLE (by omega) i)).polar_p j
  sq i s := by
    cases s
    · simpa using (isHyperbolicPair (K := K) (a := a) (Fin.castLE (by omega) i)).sq_q
    · simpa using (isHyperbolicPair (K := K) (a := a) (Fin.castLE (by omega) i)).sq_p

/-- Let `n ≥ 4`, let `K` be a field, and let `a ∈ K`. Then `²D_n(K)` is not solvable: the Siegel
transformations of coordinates of three hyperbolic pairs form a set of which every element is a
commutator of two elements, and their images in `²D_n(K)` are not all `1`. -/
theorem not_isSolvableGroup (hn : 4 ≤ n) : ¬ IsSolvableGroup (MinusTypeOrthogonalGroups n K a) :=
  (threePairs hn).not_isSolvable_quotient

/-- Let `n ≥ 4`, let `K` be a field, and let `a ∈ K`. Then `²D_n(K)` is not nilpotent, since it is
not solvable. -/
theorem not_isNilpotentGroup (hn : 4 ≤ n) : ¬ IsNilpotentGroup (MinusTypeOrthogonalGroups n K a) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup hn)

end Catalogue.MinusTypeOrthogonalGroups
