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
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageBoxes
import OpenTanuki.Additivity.ExplicitPair.StripBounds.RelativeFlag
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImagePair
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageSpan
import OpenTanuki.Additivity.ExplicitPair.StripBounds.SplitImageCheck
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.SplitImageData
import OpenTanuki.Additivity.ExplicitPair.StripBounds.QuotientChart
import OpenTanuki.Additivity.ExplicitPair.StripBounds.QuotientModels
import OpenTanuki.Additivity.ExplicitPair.StripBounds.QuotientSeeds
import OpenTanuki.Additivity.ExplicitPair.StripBounds.SeededRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairedDifference
import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairedImageTerm
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedLinear
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedCount
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedQuotient
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedIndividual
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedSpan
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedImage
import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedImageCheck
import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedImageData
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData

/-!
# The explicit pair: lower bounds behind the strip comparisons

The strip comparisons of `ProfileChecks/Recurrences.lean` are integer recurrences. Their base
functions bound pair ranks from below, that is, dimensions of spans of products of projected
factors. Their steps and seeds bound the ranks of derivatives in boxes of retained coordinates.
The modules in `StripBounds/` prove these bounds for the true quantities, as follows.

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
* `StripBounds/ImageBoxes.lean`, `StripBounds/ImageSpan.lean`: projections of arbitrary spaces of
  tensors and of matrices to boxes, the steps for them, prefixed coordinates, the closure of
  tables below box projections with an exchange property, and generic coordinate flags over `ℚ`
  after a fixed block of coordinates for spans of matrices.
* `StripBounds/RelativeFlag.lean`: generic coordinate flags over `ℚ` after a fixed block of
  coordinates for pair ranks.
* `StripBounds/ImagePair.lean`: pivot charts of row spaces with rows over `ℚ`, and the ordinary
  pair test for the retained coordinates of projected core factors and for any two distinct
  generic core factors.
* `StripBounds/SplitImageCheck.lean`, `StripBounds/SplitImageData.lean`: the recurrence of
  restored images with the ordinary bound and the split bound (the ordinary test of the quotiented
  corner plus the larger ordinary test of the two shifted blocks), its certificates and the `615`
  strip profiles they cover.
* `StripBounds/ImageRecurrence.lean`: a recurrence of restored images whose pair bounds are at most
  the split bounds and whose seed is at most the projected tangent seed has value at most the rank
  of the frozen derivative in the directions of all factors.
* `StripBounds/QuotientChart.lean`, `StripBounds/QuotientModels.lean`,
  `StripBounds/QuotientSeeds.lean`: quotient charts of the maps, models of the quotient factors
  and of the partial quotient factors, and the recurrence in quotient boxes as a lower bound for
  the tangent spaces at these factors. This covers the bottom value without a retained mode and
  the start of every mode with any number of restored directions (`modeStart`), which contains
  the extra starts and the retained modes.
* `StripBounds/SeededRecurrence.lean`: the recurrence of restored images with split pair bounds
  and the seed bound `seedBound` (the projected tangent seed, the bottom value without a retained
  mode, and the bottom values of the starts of all modes) bounds the frozen derivative.
* `StripBounds/PairedDifference.lean`, `StripBounds/PairedImageTerm.lean`: the two-block test
  `pairedDifference` bounds block pair ranks, and the two-block bound `pairedImageTerm` is at most
  the gain of a step of the recurrence of restored images.
* `StripBounds/AugmentedLinear.lean`, `StripBounds/AugmentedCount.lean`,
  `StripBounds/AugmentedQuotient.lean`, `StripBounds/AugmentedIndividual.lean`,
  `StripBounds/AugmentedSpan.lean`, `StripBounds/AugmentedImage.lean`: the joint bounds `augmented`
  are at most the gains, and so are the pair bounds `augmentedImagePair`.
* `StripBounds/CombinedImageCheck.lean`, `StripBounds/CombinedRecurrence.lean`: certificates of the
  recurrence of restored images for any pair bound and with seeds from quotient boxes. Every pair
  bound below the gains (`PairBoundBelowGains`) gives a recurrence with the seed bound whose value
  is at most the rank of the frozen derivative, and the maximum of two such pair bounds is again
  one. The combined pair bound (the larger of the split and the two-block bounds) is one.
* `StripBounds/CombinedImageData.lean`: the certificates with combined pair bounds of `754` strip
  profiles, and the list of the other `266`.
* `StripBounds/FullRecurrence.lean`, `StripBounds/FullImageData.lean`: the pair bound `imagePair`
  and the full pair bound `fullImagePair` are below the gains, and the certificates with full pair
  bounds of the other `266` strip profiles.

Together, the certificates of `StripBounds/CombinedImageData.lean` and
`StripBounds/FullImageData.lean` cover all `1020` strip profiles.
-/
