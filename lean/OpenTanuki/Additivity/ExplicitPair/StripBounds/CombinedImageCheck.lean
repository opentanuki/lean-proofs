import OpenTanuki.Additivity.ExplicitPair.StripBounds.SplitImageCheck

/-!
# Strip bounds: certificates of the recurrence of restored images with seeds from quotient boxes

Fix a profile `p` with coranks `f_i = n_i - p_i`. The recurrence of restored images of
`StripBounds/SplitImageCheck.lean` has the nodes `0, 1, …, p_i` in each mode `i`. At `a` and `b`
restored image directions of two modes `i` and `j`, its step gains the dimension of a space of
`(f_i + a) × (f_j + b)` matrices. This module checks certificates of this recurrence for any pair
bound `pair` and with seeds from the recurrence in quotient boxes.

* The combined pair bound (`combinedPair`) is the larger of the split bound `splitImagePair` and
  the two-block bound. The two-block bound is the ordinary test with output widths `f_i` and `f_j`
  and budget `f_i (n_i - f_i) + f_j (n_j - f_j)`, plus the two-block test `pairedDifference` with
  raw widths `(n_i, n_j)` and `(n_j, n_i)` and output widths `(a, f_j)` and `(b, f_i)`.
* The full pair bound (`fullImagePair`) is the larger of the combined pair bound and the pair
  bound `imagePair` of `ProfileChecks/Recurrences.lean`, which adds the joint bounds `augmented`.
* The start of mode `i` with `k ≤ p_i` restored directions (`seededModeStart`) sits at the state
  `k e_i`. Its bound is the bottom value of the recurrence in quotient boxes with widths `f_i + k`
  in mode `i` and `f_m` elsewhere, caps `min(f_i + k, p_i)` in mode `i` and `p_m` elsewhere,
  retained mode `i` and source width `n_i + p_i - k`, or `n_i` if `f_i = 0`.

A certificate is a list of rows. The first row is `[p_0, p_1, p_2, kind, i, k]`. The next three
rows are the start state, the closure steps and the path steps of the recurrence of restored
images. For the kinds `2` and `3`, three more rows give the start state, the closure steps and the
path steps of a recurrence in quotient boxes. All are encoded as in
`ProfileChecks/Certificate.lean`. The path of the recurrence of restored images starts with the
bound given by the kind (`seededImageStart`):

* kind `0`: zero, at any state;
* kind `1`: the projected tangent seed `1851 + ∏ f_i - ∏ n_i`, at the state `(0, 0, 0)`;
* kind `2`: the checked bound of the recurrence in quotient boxes without a retained mode at the
  widths `f_i`, at the state `(0, 0, 0)`;
* kind `3`: the checked bound of the recurrence in quotient boxes of the start of mode `i` with
  `k` restored directions, at the state `k e_i`.

The recurrences in quotient boxes use the Jacobian bounds `2200` and `2116`. The path must end
above `26 (37 - 2) + D(p)` (`checkSeededImage`). The soundness of the check is proved in
`StripBounds/CombinedRecurrence.lean`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The combined pair bound of the recurrence of restored images of profile `p` for the modes
`i, j` with `a` and `b` restored image directions: the larger of the split bound and the two-block
bound, which is the ordinary test with output widths `f_i` and `f_j` plus the two-block test with
output widths `(a, f_j)` and `(b, f_i)`. -/
def combinedPair (p : Profile) (i j a b : ℕ) : ℕ :=
  max (splitImagePair p i j a b)
    (ordinary q (width i) (width j) (corank p i) (corank p j)
        (corank p i * (width i - corank p i) + corank p j * (width j - corank p j)) +
      pairedDifference (width i) (width j) (width j) (width i) a (corank p j) b (corank p i))

/-- The full pair bound of the recurrence of restored images of profile `p` for the modes `i, j`
with `a` and `b` restored image directions: the larger of the combined pair bound and the pair bound
`imagePair` of the profile checks, which adds the joint bounds `augmented`. -/
def fullImagePair (p : Profile) (i j a b : ℕ) : ℕ :=
  max (combinedPair p i j a b) (imagePair p i j a b)

/-- The start of mode `i` with `k` restored image directions: the state `k e_i`, and the caps
`min(f_i + k, p_i)` in mode `i` and `p_m` elsewhere, the largest widths `f_i + k` in mode `i` and
`f_m` elsewhere, the retained mode `i` and the source width `n_i + p_i - k`, or `n_i` if
`f_i = 0`, of the recurrence in quotient boxes that bounds the rank there. -/
def seededModeStart (p : Profile) (i k : ℕ) : ExtraSeed :=
  let f := corank p
  let widths := mk3 fun m => if m = i then f m + k else f m
  { state := mk3 fun m => if m = i then k else 0
    caps := mk3 fun m => if m = i then min (widths.get i) (p.get i) else p.get m
    widths := widths
    mode := i
    source := if f i ≠ 0 then width i + (p.get i - k) else width i }

/-- The starting bound of the recurrence of restored images of profile `p` at the state `c`, by the
kind `kind` of the certificate: `0` zero; `1` the projected tangent seed at the start; `2` the
checked bound of the recurrence in quotient boxes without a retained mode at the start; `3` the
checked bound of the recurrence in quotient boxes of the start of mode `i` with `k` restored
directions, at its state. -/
def seededImageStart (p : Profile) (kind i k : ℕ) (c : ℕ × ℕ × ℕ) (bStart : ℕ)
    (bFacts bSteps : List ℕ) : Option ℕ :=
  if kind = 0 then some 0
  else if kind = 1 then
    if c = (0, 0, 0) then some (tangentSeed p) else none
  else if kind = 2 then
    if c = (0, 0, 0) then checkBottom 2200 2116 p (stripWidths p none) none 0 bStart bFacts bSteps
    else none
  else if kind = 3 then
    if i < 3 ∧ k ≤ p.get i ∧ c = (seededModeStart p i k).state then
      checkBottom 2200 2116 (seededModeStart p i k).caps (seededModeStart p i k).widths (some i)
        (seededModeStart p i k).source bStart bFacts bSteps
    else none
  else none

/-- Checks a certificate of the recurrence of restored images with the pair bounds `pair p` and
seeds from the quotient boxes. The rows are the profile and the kind of the starting bound, the
start state, the closure steps and the path steps, and, for the kinds `2` and `3`, those of a
recurrence in quotient boxes. The path starts with the bound `seededImageStart` and must end above
`26 (37 - 2) + D(p)`. -/
def checkSeededImage (pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ) (cert : List (List ℕ)) : Bool :=
  let h := cert.getD 0 []
  let p := certProfile cert
  let start := (cert.getD 1 []).getD 0 0
  match seededImageStart p (h.getD 3 0) (h.getD 4 0) (h.getD 5 0) (decodeState start)
      ((cert.getD 4 []).getD 0 0) (cert.getD 5 []) (cert.getD 6 []) with
  | some v₀ =>
    match checkStrip (imageNodes p none) (pair p) start (cert.getD 2 []) (cert.getD 3 []) v₀ with
    | some v => decide (threshold p < v)
    | none => false
  | none => false

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
