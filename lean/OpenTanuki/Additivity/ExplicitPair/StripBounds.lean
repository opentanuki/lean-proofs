import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairSpan
import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairLocus
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Elementary
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullRank
import OpenTanuki.Additivity.ExplicitPair.StripBounds.GenericFlag
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Steps
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Tangent
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Bridge
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Generic
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Seeds
import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairTest
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ShiftedTest

/-!
# The explicit pair: lower bounds behind the strip comparisons

The strip comparisons of `ProfileChecks/Recurrences.lean` are integer recurrences. Their base
functions bound pair ranks from below, that is, dimensions of spans of products of projected
factors. Their steps and seeds bound the ranks of derivatives in boxes of retained coordinates.
The modules in `StripBounds/` prove the following parts of these bounds for the true quantities.

* `StripBounds/PairSpan.lean`: pair spans and pair ranks, with monotonicity, submodularity and
  concavity in the retained coordinates, and the closure of a table below a concave table.
* `StripBounds/PairLocus.lean`: the pairs whose product lies in a span of matrices over a
  subfield form a locus of codimension at least `⌈(ab - r) / max(a, b)⌉`.
* `StripBounds/Elementary.lean`: the elementary pair test bounds the pair rank of vectors of
  large transcendence degree, in particular of projections of independent vectors.
* `StripBounds/FullRank.lean`: generic raw pairs have full pair rank. Hence the ordinary pair
  test is a lower bound when the raw area is at most the number of pairs, and so is its starting
  value `ab + q - NM` otherwise.
* `StripBounds/GenericFlag.lean`: generic coordinate flags over an infinite subfield make the
  pair ranks of initial segments concave, so the closure of every table of lower bounds stays
  below them.
* `StripBounds/Steps.lean` and `StripBounds/Tangent.lean`: the seed and step inequalities, for
  tangent spaces of sums of pure tensors.
* `StripBounds/Seeds.lean`: the projected tangent seed `1851 + f₀ f₁ f₂ - 12 · 12 · 13` at the
  projected core, and the raw seeds of formats `8 × 11 × 25` and `10 × 10 × 22`, from the
  certified Jacobian ranks.
* `StripBounds/Bridge.lean`: a strip system whose base pair bounds and seeds are dominated by
  the true pair ranks and tangent dimensions has value at most the tangent dimension.
* `StripBounds/Generic.lean`: the elementary bound for projected core factors over the
  algebraic closure of `ℚ(z)`.
* `StripBounds/PairTest.lean`: the ordinary pair test is a lower bound for pair ranks of
  projections of generic vectors. Its starting values come from the determinantal dimensions, and
  its acceptance condition `(q - r) min(c, s_*) ≤ Δ` holds at the true pair rank `r`, by the
  incidence bound for annihilators of the pair span. The same holds for projected core factors
  and for the pair bounds of the quotient boxes outside the retained mode. More generally, every
  pair test whose raw dimensions bound the annihilators of the pair span is a lower bound.
* `StripBounds/ShiftedTest.lean`: the shifted pair test is a lower bound for pair ranks of
  shifted factors `x_h + U ξ_h` paired with `y_h + V η_h`, hence so are the pair bounds of the
  quotient boxes in the retained mode.

The two-block and augmented tests (`pairedDifference`, `augmented`), and hence the full pair
bound `imagePair` of the recurrence of restored images, the extra starts, and the identification
of the projected factors of the strip boxes with the factors in these statements are outside
these modules.
-/
