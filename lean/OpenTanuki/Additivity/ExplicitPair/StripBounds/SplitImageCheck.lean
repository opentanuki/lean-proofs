import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Certificate

/-!
# Strip bounds: the recurrence of restored images with split pair bounds

Fix a profile `p` with coranks `f_i = n_i - p_i`. The recurrence of restored images of
`ProfileChecks/Recurrences.lean` has the nodes `0, 1, …, p_i` in each mode `i`. At `a` and `b`
restored image directions of two modes `i` and `j`, its step gains the dimension of a space of
`(f_i + a) × (f_j + b)` matrices, spanned by the pair products of the projected core factors and
by sums of two shifted pair products. The pair bound `imagePair` bounds this dimension from below
in four ways. This module keeps the first bound and a simplified second one (`splitImagePair`).

* The ordinary bound (`ordinaryImagePair`): the ordinary pair test with raw widths `n_i` and
  `n_j`, output widths `f_i + a` and `f_j + b` and budget `f_i (p_i - a) + f_j (p_j - b)`.
* The split bound (`splitImageTerm`). The projection to the first `f_i` rows and `f_j` columns
  sees only the pair products of the quotiented factors, which gives the ordinary test with output
  widths `f_i` and `f_j` and budget `f_i (n_i - f_i) + f_j (n_j - f_j)`. The kernel of this
  projection contains the shifted sums, whose blocks of size `a × f_j` and `f_i × b` are pair
  products of independent factors. This adds the larger of the ordinary tests with output widths
  `(a, f_j)` and `(b, f_i)` and budgets `a (n_i - a) + f_j (n_j - f_j)` and
  `b (n_j - b) + f_i (n_i - f_i)`. The pair bound `imagePair` has the two-block test
  `pairedDifference` in place of this larger value, which is its starting value.

The recurrence with the larger of the two bounds and a single seed at the start is
`splitImageSystem`. A certificate is a list of four rows: the profile, the start state, the
closure steps and the path steps, encoded as in `ProfileChecks/Certificate.lean`. The path starts
with the projected tangent seed `1851 + ∏ f_i - ∏ n_i` at the state `(0, 0, 0)`, or with zero at
any other state, and must end above `26 (37 - 2) + D(p)`. An accepted certificate proves
`26 (37 - 2) + D(p) < value` for every seed at least `1851 + ∏ f_i - ∏ n_i`
(`checkSplitImage_sound`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The ordinary pair bound of the recurrence of restored images of profile `p` for the modes
`i, j` with `a` and `b` restored image directions: the ordinary pair test with raw widths `n_i`
and `n_j`, output widths `f_i + a` and `f_j + b` and budget `f_i (p_i - a) + f_j (p_j - b)`. -/
def ordinaryImagePair (p : Profile) (i j a b : ℕ) : ℕ :=
  ordinary q (width i) (width j) (corank p i + a) (corank p j + b)
    (corank p i * (p.get i - a) + corank p j * (p.get j - b))

/-- The projected tangent seed `1851 + ∏ f_i - ∏ n_i` of profile `p`. -/
def tangentSeed (p : Profile) : ℕ := 1851 + prod3 (corank p) - prod3 width

/-- The split bound of the recurrence of restored images of profile `p` for the modes `i, j` with
`a` and `b` restored image directions: the ordinary test with output widths `f_i` and `f_j` plus
the larger of the ordinary tests with output widths `(a, f_j)` and `(b, f_i)`. -/
def splitImageTerm (p : Profile) (i j a b : ℕ) : ℕ :=
  ordinary q (width i) (width j) (corank p i) (corank p j)
      (corank p i * (width i - corank p i) + corank p j * (width j - corank p j)) +
    max (ordinary q (width i) (width j) a (corank p j)
        (a * (width i - a) + corank p j * (width j - corank p j)))
      (ordinary q (width j) (width i) b (corank p i)
        (b * (width j - b) + corank p i * (width i - corank p i)))

/-- The pair bound of the recurrence of restored images with split bounds: the larger of the
ordinary bound and the split bound. -/
def splitImagePair (p : Profile) (i j a b : ℕ) : ℕ :=
  max (ordinaryImagePair p i j a b) (splitImageTerm p i j a b)

/-- The recurrence of restored images of profile `p` with split pair bounds and the seed `v₀` at
the start: the nodes of mode `i` are `0, 1, …, p_i`. -/
def splitImageSystem (p : Profile) (v₀ : ℕ) : StripSystem where
  nodes i := List.range (p.get i + 1)
  pair := splitImagePair p
  seed b₀ b₁ b₂ := if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then v₀ else 0

/-- Checks a certificate of the recurrence of restored images with split pair bounds. The rows
are the profile, the start state, the closure steps and the path steps. The path starts with the
projected tangent seed at the state `(0, 0, 0)`, or with zero at any other state, and must end
above `26 (37 - 2) + D(p)`. -/
def checkSplitImage (cert : List (List ℕ)) : Bool :=
  let p := certProfile cert
  let start := (cert.getD 1 []).getD 0 0
  match checkStrip (imageNodes p none) (splitImagePair p) start (cert.getD 2 [])
      (cert.getD 3 []) (if decodeState start = (0, 0, 0) then tangentSeed p else 0) with
  | some v => decide (threshold p < v)
  | none => false

theorem splitImageSystem_nodes (p : Profile) (v₀ : ℕ) :
    (splitImageSystem p v₀).nodes = imageNodes p none := by
  funext i
  simp [splitImageSystem, imageNodes]

/-- Soundness of the check: an accepted certificate proves that the value of the recurrence
exceeds `26 (37 - 2) + D(p)` for every seed at least the projected tangent seed. -/
theorem checkSplitImage_sound {cert : List (List ℕ)} (h : checkSplitImage cert = true)
    {v₀ : ℕ} (hv₀ : tangentSeed (certProfile cert) ≤ v₀) :
    threshold (certProfile cert) < (splitImageSystem (certProfile cert) v₀).value := by
  unfold checkSplitImage at h
  simp only at h
  generalize certProfile cert = p at h hv₀ ⊢
  split at h
  · rename_i v hv
    set S := splitImageSystem p v₀
    have hnode : ∀ i, S.node i 0 = 0 := by
      intro i
      simp [S, StripSystem.node, splitImageSystem]
    have hseed : (if decodeState ((cert.getD 1 []).getD 0 0) = (0, 0, 0) then tangentSeed p
        else 0) ≤ S.rank (decodeState ((cert.getD 1 []).getD 0 0)).1
          (decodeState ((cert.getD 1 []).getD 0 0)).2.1
          (decodeState ((cert.getD 1 []).getD 0 0)).2.2 := by
      split_ifs with hstart
      · rw [hstart]
        refine le_trans ?_ (S.seed_le_rank 0 0 0)
        rw [hnode, hnode, hnode]
        simpa [S, splitImageSystem] using hv₀
      · exact Nat.zero_le _
    have hval := S.checkStrip_sound' (splitImageSystem_nodes p v₀) rfl hseed hv
    exact lt_of_lt_of_le (of_decide_eq_true h) hval
  · cases h

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
