import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Certificate

/-!
# Strip bounds: the recurrence of restored images with ordinary pair bounds

Fix a profile `p` with coranks `f_i = n_i - p_i`. The recurrence of restored images of
`ProfileChecks/Recurrences.lean` has the nodes `0, 1, …, p_i` in each mode `i`. Its pair bound
`imagePair` at `a` and `b` restored image directions of two modes `i` and `j` is the largest of
four lower bounds. The first of them is the ordinary pair test with raw widths `n_i` and `n_j`,
output widths `f_i + a` and `f_j + b` and budget `f_i (p_i - a) + f_j (p_j - b)`
(`ordinaryImagePair`).

This module defines the recurrence that keeps only this first bound and starts at the box of
widths `f_i` from a single seed `v₀` (`ordinaryImageSystem`). Its value is at most the value of the
full recurrence started from `v₀`, and the module `StripBounds/ImageRecurrence.lean` proves it
directly for the frozen derivative, with the projected tangent bound
`J(n, q) - ∏ n_i + ∏ f_i` as the seed.

A certificate for this recurrence is a list of four rows: the profile `p`, the start state, the
closure steps and the path steps, encoded as in `ProfileChecks/Certificate.lean`. The check
`checkOrdinaryImage` requires the path to start at the state `(0, 0, 0)` with the seed
`1851 + ∏ f_i - ∏ n_i` and to end above `26 (37 - 2) + D(p)`. An accepted certificate proves
`26 (37 - 2) + D(p) < value` for every seed `v₀ ≥ 1851 + ∏ f_i - ∏ n_i`
(`checkOrdinaryImage_sound`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The ordinary pair bound of the recurrence of restored images of profile `p` for the modes
`i, j` with `a` and `b` restored image directions: the ordinary pair test with raw widths `n_i`
and `n_j`, output widths `f_i + a` and `f_j + b` and budget `f_i (p_i - a) + f_j (p_j - b)`. -/
def ordinaryImagePair (p : Profile) (i j a b : ℕ) : ℕ :=
  ordinary q (width i) (width j) (corank p i + a) (corank p j + b)
    (corank p i * (p.get i - a) + corank p j * (p.get j - b))

/-- The recurrence of restored images of profile `p` with ordinary pair bounds and the seed `v₀`
at the start: the nodes of mode `i` are `0, 1, …, p_i`. -/
def ordinaryImageSystem (p : Profile) (v₀ : ℕ) : StripSystem where
  nodes i := List.range (p.get i + 1)
  pair := ordinaryImagePair p
  seed b₀ b₁ b₂ := if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then v₀ else 0

/-- The projected tangent seed `1851 + ∏ f_i - ∏ n_i` of profile `p`. -/
def tangentSeed (p : Profile) : ℕ := 1851 + prod3 (corank p) - prod3 width

/-- Checks a certificate of the recurrence of restored images with ordinary pair bounds. The rows
are the profile, the start state, the closure steps and the path steps. The path must start at the
state `(0, 0, 0)` with the projected tangent seed and end above `26 (37 - 2) + D(p)`. -/
def checkOrdinaryImage (cert : List (List ℕ)) : Bool :=
  let p := certProfile cert
  let start := (cert.getD 1 []).getD 0 0
  if decodeState start = (0, 0, 0) then
    match checkStrip (imageNodes p none) (ordinaryImagePair p) start (cert.getD 2 [])
        (cert.getD 3 []) (tangentSeed p) with
    | some v => decide (threshold p < v)
    | none => false
  else false

theorem ordinaryImageSystem_nodes (p : Profile) (v₀ : ℕ) :
    (ordinaryImageSystem p v₀).nodes = imageNodes p none := by
  funext i
  simp [ordinaryImageSystem, imageNodes]

/-- Soundness of the check: an accepted certificate proves that the value of the recurrence
exceeds `26 (37 - 2) + D(p)` for every seed at least the projected tangent seed. -/
theorem checkOrdinaryImage_sound {cert : List (List ℕ)} (h : checkOrdinaryImage cert = true)
    {v₀ : ℕ} (hv₀ : tangentSeed (certProfile cert) ≤ v₀) :
    threshold (certProfile cert) < (ordinaryImageSystem (certProfile cert) v₀).value := by
  unfold checkOrdinaryImage at h
  simp only at h
  generalize certProfile cert = p at h hv₀ ⊢
  split_ifs at h with hstart
  split at h
  · rename_i v hv
    set S := ordinaryImageSystem p v₀
    have hnode : ∀ i, S.node i 0 = 0 := by
      intro i
      simp [S, StripSystem.node, ordinaryImageSystem]
    have hseed : tangentSeed p ≤ S.rank (decodeState ((cert.getD 1 []).getD 0 0)).1
        (decodeState ((cert.getD 1 []).getD 0 0)).2.1
        (decodeState ((cert.getD 1 []).getD 0 0)).2.2 := by
      rw [hstart]
      refine le_trans ?_ (S.seed_le_rank 0 0 0)
      rw [hnode, hnode, hnode]
      simpa [S, ordinaryImageSystem] using hv₀
    have hval := S.checkStrip_sound' (ordinaryImageSystem_nodes p v₀) rfl hseed hv
    exact lt_of_lt_of_le (of_decide_eq_true h) hval
  · cases h

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
