import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.PairTests
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Strips

/-!
# Profile checks: the coordinate strip comparisons

Fix a profile `p` with coranks `f_i = n_i - p_i`, and let `E_i` be the image of `L_i`. The frozen
derivative of a modified core can be projected by quotienting some modes by their images `E_i` and
retaining coordinates in each mode. Its rank is bounded below by two strip recurrences.

* `bottom J₁ J₂ p w keep source` works in the quotient by the images, except for at most one
  retained mode `keep` whose factor carries its shift. The boxes have widths at most `w`, the pair
  bounds are the ordinary pair tests (and the shifted pair tests involving the retained mode),
  and the seeds come from the Jacobian ranks of the raw boxes: at a box `b` whose raw widths sort
  to `(8, 11, 25)` or `(10, 10, 22)`, the seed is `J(b^raw, q) - ∏ b^raw_i + ∏ b_i`, clamped at
  zero, with `J₁ = J((8, 11, 25), q)` and `J₂ = J((10, 10, 22), q)`.
* `imagePairs J₁ J₂ p keep initial` restores the image directions one by one. The states count the
  restored image directions of each mode, the pair bound at restored counts `(a, b)` of two modes
  is the largest of the ordinary bound, the two-block bound and the joint bounds of `augmented`
  (`imagePair`), and the seed `initial` sits at the start. Without a retained mode, the boxes with
  a partial image restored in one mode of corank at most `2` get further seeds from `bottom`
  (`extraSeeds`).

For a retained mode `keep` (or none), let `b` be the widths that keep `n_i` in the retained mode and
`f_i` elsewhere, let the inside bound be the bottom value at `b`, raised without a retained mode to
`J(n, q) - ∏ n_i + ∏ f_i` (the projection of the tangent), and let the dimension bound be the image
recurrence started from the inside bound, or the inside bound plus the image recurrence started
from zero when a mode is retained. The strip test for `keep` passes if the dimension bound exceeds
`26 (37 - 2) + D(p)`, or if all widths of `b` are positive and the inside bound exceeds
`26 (∑ b_i - 2) + D'`, where `D' = ∑ p_i (2 n_i - p_i)` over the retained mode plus `∑ f_i p_i`
over the quotiented modes. The strip comparison of `p` passes if the strip test passes for some
`keep ∈ {none, 0, 1, 2}` (`StripComparison`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The triple `(g 0, g 1, g 2)`. -/
def mk3 (g : ℕ → ℕ) : Profile := (g 0, g 1, g 2)

/-- The minimum `min (g 0) (min (g 1) (g 2))` over the three modes. -/
def min3 (g : ℕ → ℕ) : ℕ := min (g 0) (min (g 1) (g 2))

/-- Three numbers in increasing order. -/
def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

/-! ## The recurrence in quotient boxes -/

/-- The pair bound of the quotient boxes for the modes `i, j` at widths `a, b`. With caps `p`, a
pair involving the retained mode `keep` is a shifted pair with shift rank at most
`min(a, p_keep)` and source width `source`; any other pair is an ordinary pair with raw widths
`a + p_i` and `b + p_j`. -/
def bottomPair (p : Profile) (keep : Option ℕ) (source : ℕ) (i j a b : ℕ) : ℕ :=
  let i' := if keep = some j then j else i
  let j' := if keep = some j then i else j
  let a' := if keep = some j then b else a
  let b' := if keep = some j then a else b
  if keep = some i' then
    let cap := min a' (p.get i')
    shifted a' b' cap source (p.get j') (cap * (a' + source - cap) + b' * p.get j')
  else ordinary q (a' + p.get i') (b' + p.get j') a' b' (a' * p.get i' + b' * p.get j')

/-- The seed of the quotient boxes at the box `(b₀, b₁, b₂)`. Its raw widths are `b_i + p_i`, or
`b_i + source` in the retained mode. If they sort to `(8, 11, 25)` or `(10, 10, 22)`, the seed is
`J₁ + ∏ b_i - 8 · 11 · 25` or `J₂ + ∏ b_i - 10 · 10 · 22`, clamped at zero; otherwise it is zero. -/
def bottomSeed (J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) (source : ℕ) (b₀ b₁ b₂ : ℕ) : ℕ :=
  let raw : ℕ → ℕ := fun i => [b₀, b₁, b₂].getD i 0 + (if keep = some i then source else p.get i)
  let s := sort3 (raw 0) (raw 1) (raw 2)
  if s = (8, 11, 25) then J₁ + b₀ * b₁ * b₂ - 8 * 11 * 25
  else if s = (10, 10, 22) then J₂ + b₀ * b₁ * b₂ - 10 * 10 * 22
  else 0

/-- The strip system of the quotient boxes with caps `p`, largest widths `w`, retained mode `keep`
and source width `source`: the nodes of mode `i` are `0, 1, …, w_i`. -/
def bottomSystem (J₁ J₂ : ℕ) (p w : Profile) (keep : Option ℕ) (source : ℕ) : StripSystem where
  nodes i := List.range (w.get i + 1)
  pair := bottomPair p keep source
  seed := bottomSeed J₁ J₂ p keep source

/-- The lower bound of the recurrence in quotient boxes. -/
def bottom (J₁ J₂ : ℕ) (p w : Profile) (keep : Option ℕ) (source : ℕ) : ℕ :=
  (bottomSystem J₁ J₂ p w keep source).value

/-! ## The recurrence of restored images -/

/-- The pair bound of the image recurrence of profile `p` for the modes `i, j` with `a` and `b`
restored image directions: the largest of the ordinary bound in widths `(f_i + a, f_j + b)`, the
ordinary bound in widths `(f_i, f_j)` plus the two-block bound, the joint bound with a partial cut,
and, when all image directions are restored, the joint bound at full widths. -/
def imagePair (p : Profile) (i j a b : ℕ) : ℕ :=
  let n := width i
  let m := width j
  let fi := corank p i
  let fj := corank p j
  let base := ordinary q n m (fi + a) (fj + b) (fi * (p.get i - a) + fj * (p.get j - b))
  let separate := pairedDifference n m m n a fj b fi
  let bounds := [base, ordinary q n m fi fj (fi * (n - fi) + fj * (m - fj)) + separate,
    augmented n m n m (p.get i) (p.get j) a b base false]
  maxList (if a = p.get i ∧ b = p.get j then
    bounds ++ [augmented n m n m a b a b (min q (n * m)) true] else bounds)

/-- An extra start of the image recurrence: the state where it sits, and the caps, widths,
retained mode and source width of the recurrence in quotient boxes that supplies its seed. -/
structure ExtraSeed where
  /-- The state of the image recurrence. -/
  state : Profile
  /-- The caps of the recurrence in quotient boxes. -/
  caps : Profile
  /-- The largest widths of the recurrence in quotient boxes. -/
  widths : Profile
  /-- The retained mode. -/
  mode : ℕ
  /-- The source width of the retained mode. -/
  source : ℕ

/-- The six orders of the three modes, in lexicographic order. -/
def orders : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- The extra starts of the image recurrence of `p` without a retained mode. For a mode `i` of
corank `f_i ≤ 2` whose two other modes have positive corank, and each number `s` of restored image
directions of mode `i` (with `1 ≤ s < p_i` if `f_i > 0`, and `0 ≤ s ≤ p_i` if `f_i = 0`), the box
with widths `f_i + s` in mode `i` and `f_j` elsewhere is a quotient box retaining mode `i` with
cap `min(f_i + s, p_i)` and source width `n_i + p_i - s` (or `n_i` if `f_i = 0`). -/
def extraSeeds (p : Profile) : List ExtraSeed :=
  let f := corank p
  orders.flatMap fun o =>
    let i := o.1
    let j := o.2.1
    let k := o.2.2
    if k < j ∨ 2 < f i ∨ f j = 0 ∨ f k = 0 then [] else
    (if f i ≠ 0 then List.range' 1 (p.get i - 1) else List.range (p.get i + 1)).map fun s =>
      let widths := mk3 fun m => if m = i then f m + s else f m
      { state := mk3 fun m => if m = i then s else 0
        caps := mk3 fun m => if m = i then min (widths.get i) (p.get i) else p.get m
        widths := widths
        mode := i
        source := if f i ≠ 0 then width i + (p.get i - s) else width i }

/-- The seed of the image recurrence at the box `w`: the largest of `initial`, if `w` is the start,
and of the bottom values of the extra starts at `w`, without a retained mode. -/
def imageSeed (J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) (initial : ℕ) (w : Profile) : ℕ :=
  let init := mk3 fun i => if keep = some i then p.get i else 0
  let entries : List (Profile × ℕ) := (init, initial) ::
    (if keep = none then (extraSeeds p).map fun e =>
      (e.state, bottom J₁ J₂ e.caps e.widths (some e.mode) e.source) else [])
  maxList (entries.filterMap fun e => if e.1 = w then some e.2 else none)

/-- The strip system of restored images: the nodes of mode `i` are `0, 1, …, p_i`, or only `p_i`
for the retained mode. -/
def imageSystem (J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) (initial : ℕ) : StripSystem where
  nodes i := if keep = some i then [p.get i] else List.range (p.get i + 1)
  pair := imagePair p
  seed b₀ b₁ b₂ := imageSeed J₁ J₂ p keep initial (b₀, b₁, b₂)

/-- The lower bound of the recurrence of restored images. -/
def imagePairs (J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) (initial : ℕ) : ℕ :=
  (imageSystem J₁ J₂ p keep initial).value

/-! ## The strip comparison -/

/-- The widths of the projected box: `n_i` in the retained mode and `f_i` elsewhere. -/
def stripWidths (p : Profile) (keep : Option ℕ) : Profile :=
  mk3 fun i => if keep = some i then width i else corank p i

/-- The source width of the retained mode: `n_keep`, or `0` without a retained mode. -/
def stripSource : Option ℕ → ℕ
  | none => 0
  | some i => width i

/-- The inside bound: the bottom value at the projected box, raised without a retained mode to the
projected tangent bound `J₀ - ∏ n_i + ∏ f_i`. -/
def stripInside (J₀ J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) : ℕ :=
  let b := bottom J₁ J₂ p (stripWidths p keep) keep (stripSource keep)
  if keep = none then max b (J₀ + prod3 (corank p) - prod3 width) else b

/-- The dimension bound: the image recurrence started from the inside bound, or, with a retained
mode, the inside bound plus the image recurrence started from zero. -/
def stripDimension (J₀ J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) : ℕ :=
  if keep = none then imagePairs J₁ J₂ p none (stripInside J₀ J₁ J₂ p none)
  else stripInside J₀ J₁ J₂ p keep + imagePairs J₁ J₂ p keep 0

/-- The projected cost `D'`: `p_i (2 n_i - p_i)` in the retained mode and `p_i f_i` in the
quotiented modes. -/
def projectedCost (p : Profile) (keep : Option ℕ) : ℕ :=
  sum3 fun i => if keep = some i then p.get i * (2 * width i - p.get i) else p.get i * corank p i

/-- The strip test of `p` with retained mode `keep`: the dimension bound exceeds
`26 (37 - 2) + D(p)`, or all projected widths are positive and the inside bound exceeds
`26 (∑ b_i - 2) + D'`. -/
def StripTest (J₀ J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) : Prop :=
  threshold p < stripDimension J₀ J₁ J₂ p keep ∨
    (0 < min3 (stripWidths p keep).get ∧
      projectedCost p keep + 26 * (sum3 (stripWidths p keep).get - 2) <
        stripInside J₀ J₁ J₂ p keep)

/-- The strip comparison of `p`: the strip test passes for some retained mode, or for none. Here
`J₀ = J((12, 12, 13), q)`, `J₁ = J((8, 11, 25), q)` and `J₂ = J((10, 10, 22), q)`. -/
def StripComparison (J₀ J₁ J₂ : ℕ) (p : Profile) : Prop :=
  ∃ keep ∈ [none, some 0, some 1, some 2], StripTest J₀ J₁ J₂ p keep

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
