import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.ShortTests
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Width
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripComparisons
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.ClosureBounds
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates

/-!
# The explicit pair: integer checks for the rank bound of the modified cores

A modified core of the explicit pair has `q = 53` terms in format `12 × 12 × 13` and three maps
`L_i` of ranks `p_i`. Its rank is at least `27` once the transcendence degree of its entries
exceeds `26 (37 - 2)`. The derivative of the entries splits into the derivative with the maps `L_i`
held constant and a part that factors through the entries of the `L_i`, of rank at most
`D(p) = ∑ p_i (2 n_i - p_i)`. So the rank is at least `27` once a lower bound for the rank of the
first part exceeds `26 (37 - 2) + D(p)`. These lower bounds are integer recurrences in the profile
`p = (p₀, p₁, p₂)` and in Jacobian ranks `J b₀ b₁ b₂ h`, lower bounds for the transcendence degrees
of the entries of generic sums of `h` pure tensors in format `b₀ × b₁ × b₂`. This module collects
the integer checks.

* `profile_cases`: every profile with `p₀ ≤ p₁` passes the projection test, the restricted tangent
  test or the strip comparison, given the five Jacobian bounds `J(12, 12, 13; 53) ≥ 1851`,
  `J(11, 11, 12; 41) ≥ 1312`, `J(11, 11, 12; 42) ≥ 1344`, `J(8, 11, 25; 53) ≥ 2200` and
  `J(10, 10, 22; 53) ≥ 2116`. The projection test covers `3` profiles, the restricted tangent
  test `251` and the strip comparison `1020`.
* `profile_cases_or_swap`: the same for every profile in range, after the swap of the two modes of
  width `12` when `p₀ > p₁`.
* `profile_cases_binary`: the five bounds hold for the binary Jacobian ranks `binaryJacobianRank`
  by the rank certificates of `JacobianCertificates.lean`, so the case split holds for them
  outright.
* `widthCriterion_layouts` (in `ProfileChecks/Width.lean`): the width criterion of the attachment
  layouts holds for every rank `ρ ≤ 26` in each of the three layouts.

The tests themselves are stated in `ProfileChecks/Basic.lean` (projection and restricted tangent
tests), `ProfileChecks/Recurrences.lean` (strip comparison) and `ProfileChecks/Width.lean` (width
criterion). Their soundness, that is, that each test proves the rank bound, is not part of these
modules. For the strip comparison, `ProfileChecks/ClosureBounds.lean` reduces it to local
inequalities: a closed pair table stays below any table that dominates the base entries and
satisfies the closure inequalities, and the strip value stays below any function of the states
that dominates the seeds and satisfies the step inequalities.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

open MvPolynomial OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

/-- Every profile `p` with `p₀ ≤ p₁` passes the projection test, the restricted tangent test or the
strip comparison, provided the Jacobian bounds satisfy `J(12, 12, 13; 53) ≥ 1851`,
`J(11, 11, 12; 41) ≥ 1312`, `J(11, 11, 12; 42) ≥ 1344`, `J(8, 11, 25; 53) ≥ 2200` and
`J(10, 10, 22; 53) ≥ 2116`. -/
theorem profile_cases (J : ℕ → ℕ → ℕ → ℕ → ℕ) (h₀ : 1851 ≤ J 12 12 13 53)
    (h₁ : 1312 ≤ J 11 11 12 41) (h₂ : 1344 ≤ J 11 11 12 42) (h₃ : 2200 ≤ J 8 11 25 53)
    (h₄ : 2116 ≤ J 10 10 22 53) {p : Profile} (hp : p ∈ allProfiles) :
    ProjectionTest J p ∨ RestrictedTest (J 12 12 13 53) p ∨
      StripComparison (J 12 12 13 53) (J 8 11 25 53) (J 10 10 22 53) p := by
  rcases mem_cover hp with h | h | h
  · exact Or.inl (projectionTest_of_le J h₀ h₁ h₂ p h)
  · exact Or.inr (Or.inl (restrictedTest_of_le h₀ p h))
  · exact Or.inr (Or.inr (stripComparison_of_mem h₀ h₃ h₄ p h))

/-- The case split for every profile with `p₀ ≤ 12`, `p₁ ≤ 12` and `p₂ ≤ 13`: either `p` or, after
the swap of the two modes of width `12`, the profile `(p₁, p₀, p₂)` passes one of the three
tests. -/
theorem profile_cases_or_swap (J : ℕ → ℕ → ℕ → ℕ → ℕ) (h₀ : 1851 ≤ J 12 12 13 53)
    (h₁ : 1312 ≤ J 11 11 12 41) (h₂ : 1344 ≤ J 11 11 12 42) (h₃ : 2200 ≤ J 8 11 25 53)
    (h₄ : 2116 ≤ J 10 10 22 53) {p : Profile} (hp₀ : p.1 ≤ 12) (hp₁ : p.2.1 ≤ 12)
    (hp₂ : p.2.2 ≤ 13) :
    ∃ p' ∈ [p, (p.2.1, p.1, p.2.2)], ProjectionTest J p' ∨ RestrictedTest (J 12 12 13 53) p' ∨
      StripComparison (J 12 12 13 53) (J 8 11 25 53) (J 10 10 22 53) p' := by
  rcases mem_allProfiles_or_swap hp₀ hp₁ hp₂ with h | h
  · exact ⟨p, List.mem_cons_self .., profile_cases J h₀ h₁ h₂ h₃ h₄ h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      profile_cases J h₀ h₁ h₂ h₃ h₄ h⟩

/-- The binary Jacobian rank `J(b, h)`: the rank over `𝔽₂` of the Jacobian matrix of the entries
of the generic sum of `h` pure tensors in format `b₀ × b₁ × b₂`, with respect to the coordinates of
the factors, evaluated at the binary point `jacobianPoint`. -/
noncomputable def binaryJacobianRank (b₀ b₁ b₂ h : ℕ) : ℕ :=
  ((jacobianMatrix (genericEntries (ZMod 2) b₀ b₁ b₂ h)).map (eval jacobianPoint)).rank

/-- With the binary Jacobian ranks, every profile `p` with `p₀ ≤ p₁` passes the projection test,
the restricted tangent test or the strip comparison. -/
theorem profile_cases_binary {p : Profile} (hp : p ∈ allProfiles) :
    ProjectionTest binaryJacobianRank p ∨ RestrictedTest (binaryJacobianRank 12 12 13 53) p ∨
      StripComparison (binaryJacobianRank 12 12 13 53) (binaryJacobianRank 8 11 25 53)
        (binaryJacobianRank 10 10 22 53) p :=
  profile_cases binaryJacobianRank le_rank_jacobian_12_12_13 le_rank_jacobian_11_11_12_terms41
    le_rank_jacobian_11_11_12_terms42 le_rank_jacobian_8_11_25 le_rank_jacobian_10_10_22 hp

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
