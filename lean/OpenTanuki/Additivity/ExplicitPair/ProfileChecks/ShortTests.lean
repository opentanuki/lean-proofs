import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Basic

/-!
# Profile checks: the projection test and the restricted tangent test

Let `J b₀ b₁ b₂ h` be lower bounds for the transcendence degrees of the entries of generic sums of
`h` pure tensors in format `b₀ × b₁ × b₂`.

* `projectionTest_of_le`: if `J(12, 12, 13; 53) ≥ 1851`, `J(11, 11, 12; 41) ≥ 1312` and
  `J(11, 11, 12; 42) ≥ 1344`, the three profiles `(0, 0, 0)`, `(0, 0, 1)` and `(0, 1, 0)` pass the
  projection test, with losses `0`, `1` and `1`. Their costs are `0`, `25` and `23`, so the numbers
  of selected terms are `53`, `41` and `42`, and the margins at the bounds are `941`, `72` and
  `138`.
* `restrictedTest_of_le`: if `J(12, 12, 13; 53) ≥ 1851`, the `251` tangent profiles pass the
  restricted tangent test. At the bound `1851` the restricted tangent bound exceeds the threshold
  by at least `1`, with equality exactly at the profiles `(5, 10, 10)` and `(9, 10, 6)`
  (`restricted_margin`), so the test depends on the exact value `1851`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The projection test of `p` with loss `d`, once the widths `b_i = n_i - d`, the number
`w = ⌊D(p) / (d + 1)⌋` and the number of selected terms `h = q - w` are computed. -/
theorem projectionTestAt_of {J : ℕ → ℕ → ℕ → ℕ → ℕ} {p : Profile} {d b₀ b₁ b₂ w h : ℕ}
    (hb₀ : width 0 - d = b₀) (hb₁ : width 1 - d = b₁) (hb₂ : width 2 - d = b₂)
    (hw : cost p / (d + 1) = w) (hh : q - w = h) (hpos : 0 < h)
    (hJ : 26 * (((b₀ + b₁ + b₂ : ℕ) : ℤ) - 2) < (J b₀ b₁ b₂ h : ℤ) - w * (b₀ + b₁ + b₂ : ℕ)) :
    ProjectionTestAt J p d := by
  unfold ProjectionTestAt
  simp only [sum3]
  rw [hb₀, hb₁, hb₂, hw, hh]
  exact ⟨hpos, by push_cast at hJ ⊢; linarith⟩

/-- The profiles `(0, 0, 0)`, `(0, 0, 1)` and `(0, 1, 0)` pass the projection test when
`J(12, 12, 13; 53) ≥ 1851`, `J(11, 11, 12; 41) ≥ 1312` and `J(11, 11, 12; 42) ≥ 1344`. -/
theorem projectionTest_of_le (J : ℕ → ℕ → ℕ → ℕ → ℕ) (h₀ : 1851 ≤ J 12 12 13 53)
    (h₁ : 1312 ≤ J 11 11 12 41) (h₂ : 1344 ≤ J 11 11 12 42) :
    ∀ p ∈ projectionProfiles, ProjectionTest J p := by
  intro p hp
  simp only [projectionProfiles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨0, by norm_num, projectionTestAt_of (b₀ := 12) (b₁ := 12) (b₂ := 13) (w := 0)
      (h := 53) rfl rfl rfl (by decide) rfl (by norm_num) ?_⟩
    push_cast
    have : (1851 : ℤ) ≤ J 12 12 13 53 := by exact_mod_cast h₀
    linarith
  · refine ⟨1, by norm_num, projectionTestAt_of (b₀ := 11) (b₁ := 11) (b₂ := 12) (w := 12)
      (h := 41) rfl rfl rfl (by decide) rfl (by norm_num) ?_⟩
    push_cast
    have : (1312 : ℤ) ≤ J 11 11 12 41 := by exact_mod_cast h₁
    linarith
  · refine ⟨1, by norm_num, projectionTestAt_of (b₀ := 11) (b₁ := 11) (b₂ := 12) (w := 11)
      (h := 42) rfl rfl rfl (by decide) rfl (by norm_num) ?_⟩
    push_cast
    have : (1344 : ℤ) ≤ J 11 11 12 42 := by exact_mod_cast h₂
    linarith

/-- The tangent profiles pass the restricted tangent test whenever `J(12, 12, 13; 53) ≥ 1851`. -/
theorem restrictedTest_of_le {J₀ : ℕ} (h : 1851 ≤ J₀) :
    ∀ p ∈ tangentProfiles, RestrictedTest J₀ p :=
  fun _ hp => (mem_tangentProfiles.1 hp).2.mono h

/-- At the Jacobian bound `1851`, the restricted tangent bound of every tangent profile exceeds the
threshold by at least `1`, and by exactly `1` only at `(5, 10, 10)` and `(9, 10, 6)`. -/
theorem restricted_margin : ∀ p ∈ tangentProfiles,
    (threshold p : ℤ) + 1 ≤ restrictedBound 1851 p ∧
      ((threshold p : ℤ) + 1 = restrictedBound 1851 p ↔ p = (5, 10, 10) ∨ p = (9, 10, 6)) := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
