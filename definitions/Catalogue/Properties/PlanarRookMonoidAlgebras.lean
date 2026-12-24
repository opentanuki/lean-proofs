import Catalogue.PlanarRookMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Catalogue.Properties.Support.UnprovedAlgebrasRook

/-! The properties of the planar rook monoid algebras `F[𝒫_n]` that the record O000289 asserts,
and their commutativity, which the record does not state.

* `F[𝒫_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid algebra
  of the planar rook monoid.
* `F[𝒫_n]` is commutative for `n ≤ 1` (`isCommutative`), and not commutative for `n ≥ 2`, since
  the planar partial maps `1 ↦ 1` and `1 ↦ 2` compose to the empty map in one order and to
  `1 ↦ 2` in the other (`not_isCommutative`).

* `ℂ[𝒫_n]` is semisimple (`isSemisimple`), as the record asserts: the inverse of a planar
  partial bijection is planar (`isPlanar_invWord`), so the planar rook monoid is represented
  faithfully by partial bijections closed under inversion, and
  `Catalogue.Properties.UnprovedAlgebras.isSemisimple_partialMaps` applies. -/

namespace Catalogue

open OpenTanuki Properties

namespace PlanarRookMonoidAlgebras

/-- `F[𝒫_n]` is associative. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (PlanarRookMonoidAlgebras n F) :=
  isAssociative_of_semigroup _

/-- `F[𝒫_n]` is unital, with the identity bijection of `{1, …, n}` as its identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (PlanarRookMonoidAlgebras n F) :=
  isUnital_of_mulOneClass _

/-- `F[𝒫_n]` is commutative for `n ≤ 1`, since the elements of `𝒫_n` then commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (PlanarRookMonoidAlgebras n F) := by
  refine ListMonoid.isCommutative_of_comm _ ?_
  interval_cases n <;> decide

/-- `F[𝒫_n]` is not commutative for `n ≥ 2`: the planar partial bijections `1 ↦ 1` and `1 ↦ 2` do
not commute. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (PlanarRookMonoidAlgebras n F) :=
  ListMonoid.partialMaps_not_isCommutative hn
    (by rw [IsPlanar, filter_pointWord n one_ne_zero]; decide)
    (by rw [IsPlanar, filter_pointWord n two_ne_zero]; decide) F

section Semisimple

open Properties.UnprovedAlgebras

/-- The inverse word of a planar partial bijection is planar. -/
theorem isPlanar_invWord {n : ℕ} {f : List ℕ}
    (hf : IsPlanar f = true) :
    IsPlanar (invWord n f) = true := by
  simp only [IsPlanar, decide_eq_true_eq] at hf ⊢
  have hinj : IsInjWord f := List.nodup_iff_pairwise_ne.mpr (hf.imp Nat.ne_of_lt)
  refine pairwise_filter_of_getD fun i j hij hj hi0 hj0 => ?_
  rw [length_invWord] at hj
  rw [getD_invWord f ⟨i, by omega⟩] at hi0 ⊢
  rw [getD_invWord f ⟨j, hj⟩] at hj0 ⊢
  obtain ⟨xi, hxi, hfi⟩ := exists_of_invVal_ne_zero hinj ⟨i, by omega⟩ hi0
  obtain ⟨xj, hxj, hfj⟩ := exists_of_invVal_ne_zero hinj ⟨j, hj⟩ hj0
  rw [hxi, hxj]
  simp only at hfi hfj
  by_contra hle
  rcases Nat.lt_or_ge (xj : ℕ) xi with hlt | hge
  · have := getD_rel_of_pairwise hf hlt (by omega) (by omega)
    omega
  · have hx : (xi : ℕ) = xj := by omega
    rw [hx] at hfi
    omega

/-- The complex planar rook monoid algebra `ℂ[𝒫_n]` is semisimple. -/
theorem isSemisimple (n : ℕ) :
    IsSemisimple (PlanarRookMonoidAlgebras n ℂ) :=
  isSemisimple_partialMaps
    (fun f _ _ hf => by
      simp only [IsPlanar, decide_eq_true_eq] at hf
      exact List.nodup_iff_pairwise_ne.mpr (hf.imp Nat.ne_of_lt))
    (fun f _ _ hf => isPlanar_invWord hf)

end Semisimple

end PlanarRookMonoidAlgebras

end Catalogue
