import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Basic

/-!
# Profile checks: lower bounds for spans of projected pair products

Let `S` be the span of `q'` products `v_h ⊗ w_h` in a space of `a × b` matrices, where the factors
are images of generic raw vectors under maps that use at most `Δ` parameters (the *budget*). The
functions of this module compute lower bounds for `dim S` by testing trial values `r` in increasing
order and returning the first one that satisfies a set of necessary conditions. Each function
evaluates one integer recurrence. Soundness of the conditions is not proved here: the functions
only fix the integers that the later arguments must justify.

* `determinantal a b` is the list `D_s = s (a + b - s)` for `0 ≤ s ≤ min(a, b)`, the dimensions of
  the varieties of `a × b` matrices of rank at most `s`.
* `twoBlocks a b c d` is the analogous list for block-diagonal pairs with blocks of sizes `a × b`
  and `c × d`: entry `s` is the maximum of `D_i(a, b) + D_{s-i}(c, d)` over the splittings of `s`
  into ranks within the two ranges.
* `pairTest q area lower budget raw projected separate` tests trial ranks `r`. With raw dimensions
  `D_s` (the list `raw`), output dimensions `P_s` (the list `projected`) and `c = area - r`, a trial
  is accepted when `(q - r) · max(min(c, s_*), e) ≤ Δ`, where `s_*` is the first index with
  `D_{s_*} ≥ q + c` and `e` sums the analogous codimensions of the separate blocks. Trials start
  at the largest of `lower`, `area + q - D_last` and `P_s - (D_s - q)₊`, and run below
  `min(area, q)`. The result is `area` when `q ≥ D_last`, and `min(area, q)` when no trial passes.
* `elementary q a b budget` is the first `r ≤ min(ab, q)` with
  `(q - r) ⌈(ab - r) / max(a, b)⌉ ≤ Δ`, and `0` if `a = 0` or `b = 0`.
* `ordinary q n m a b budget` combines the two for an ordinary pair with raw widths `n, m` and
  output widths `a, b`.
* `pairedDifference` treats a list of two pair products with four independent raw factors, with
  the block-diagonal dimension lists and the two marginal blocks as separate conditions.
* `shifted a b cap source drop budget` treats a shifted first factor: the raw dimensions are
  `D_s = P_s + s · drop + k (source + s - k)` with `k = min(s, cap)`.
* `overlapPenalty k f g` is `ε_k = max(0, max αβ - α(f - k + α) - β(g - k + β))` over
  `(k - f)₊ ≤ α ≤ k` and `(k - g)₊ ≤ β ≤ k`.
* `augmented` bounds the joint span of ordinary pairs and of differences of shifted pairs, through
  the individual and the grouped counts of linear conditions.

All quantities are natural numbers. Where an integer difference can be negative, it is clamped at
zero in the formulas by a maximum with zero or with a nonnegative lower bound, and truncated
subtraction gives the same value.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The first index `i` with `v ≤ l_i`, and the length of `l` if there is none. -/
def firstIndexGe (l : List ℕ) (v : ℕ) : ℕ := l.findIdx fun d => decide (v ≤ d)

/-- The dimensions `D_s = s (a + b - s)`, `0 ≤ s ≤ min(a, b)`, of the varieties of `a × b`
matrices of rank at most `s`. -/
def determinantal (a b : ℕ) : List ℕ :=
  (List.range (min a b + 1)).map fun s => s * (a + b - s)

/-- The dimensions for block-diagonal pairs of sizes `a × b` and `c × d`: entry `s` is the maximum
of `D_i(a, b) + D_{s-i}(c, d)` over the indices `i` and `s - i` within the two lists. -/
def twoBlocks (a b c d : ℕ) : List ℕ :=
  let first := determinantal a b
  let second := determinantal c d
  (List.range (first.length + second.length - 1)).map fun s =>
    let lo := s + 1 - second.length
    maxList ((List.range' lo (min (s + 1) first.length - lo)).map fun i =>
      first.getD i 0 + second.getD (s - i) 0)

/-- The pair test. For `q` products in an output space of dimension `area`, with raw dimensions
`raw`, output dimensions `projected`, parameter budget `budget` and separate blocks `separate`
(pairs of an area and its raw dimensions), it returns the first trial rank `r` that satisfies the
necessary condition `(q - r) · max(min(area - r, s_*), e) ≤ budget`. Here `s_*` is the first index
with `raw_{s_*} ≥ q + area - r`, and `e` is the sum over the separate blocks of area `A` with
`A > r` of `min(A - r, s')`, where `s'` is the first index of the block's raw dimensions that
reaches `q + A - r`. -/
def pairTest (q area lower budget : ℕ) (raw projected : List ℕ)
    (separate : List (ℕ × List ℕ)) : ℕ :=
  let last := raw.getLastD 0
  if last ≤ q then area else
  let lower := ((projected.zip raw).map fun pd => pd.1 - (pd.2 - q)).foldl max
    (max lower (area + q - last))
  let trial (r : ℕ) : Bool :=
    let missing := area - r
    let s := firstIndexGe raw (q + missing)
    let extra := (separate.map fun br =>
      let c := br.1 - r
      if 0 < c then min c (firstIndexGe br.2 (q + c)) else 0).sum
    decide ((q - r) * max (min missing s) extra ≤ budget)
  ((List.range' lower (min area q - lower)).find? trial).getD (min area q)

/-- The elementary pair test: the first `r ≤ min(ab, q)` with
`(q - r) ⌈(ab - r) / max(a, b)⌉ ≤ budget`, and `0` if `a = 0` or `b = 0`. -/
def elementary (q a b budget : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else
  ((List.range (min (a * b) q + 1)).find? fun r =>
    decide ((q - r) * ceilDiv (a * b - r) (max a b) ≤ budget)).getD (min (a * b) q)

/-- The ordinary pair test for `q` products with raw widths `n, m`, output widths `a, b` and the
given budget. -/
def ordinary (q n m a b budget : ℕ) : ℕ :=
  pairTest q (a * b) (elementary q a b budget) budget (determinantal n m) (determinantal a b) []

/-- The pair test for lists of two pair products, with raw widths `(n, m)` and `(h, k)` and output
widths `(a, b)` and `(c, d)`, and the sum of the four quotient budgets. -/
def pairedDifference (n m h k a b c d : ℕ) : ℕ :=
  let budget := a * (n - a) + b * (m - b) + c * (h - c) + d * (k - d)
  let lower := max (ordinary q n m a b (a * (n - a) + b * (m - b)))
    (ordinary q h k c d (c * (h - c) + d * (k - d)))
  pairTest q (a * b + c * d) lower budget (twoBlocks n m h k) (twoBlocks a b c d)
    [(a * b, determinantal n m), (c * d, determinantal h k)]

/-- The pair test for a shifted first factor of output width `a`, shift rank at most `cap` and
source width `source`, paired with an ordinary factor of output width `b` and additional raw width
`drop`. -/
def shifted (a b cap source drop budget : ℕ) : ℕ :=
  let projected := determinantal a b
  let raw := projected.zipIdx.map fun vs =>
    vs.1 + vs.2 * drop + min vs.2 cap * (source + vs.2 - min vs.2 cap)
  pairTest q (a * b) (elementary q a b budget) budget raw projected []

/-- The overlap penalty `ε_k = max(0, max αβ - α(f - k + α) - β(g - k + β))` over
`(k - f)₊ ≤ α ≤ k` and `(k - g)₊ ≤ β ≤ k`. -/
def overlapPenalty (k f g : ℕ) : ℕ :=
  maxList ((List.range' (k - f) (k + 1 - (k - f))).flatMap fun α =>
    (List.range' (k - g) (k + 1 - (k - g))).map fun β =>
      α * β - (α * (f + α - k) + β * (g + β - k)))

/-- The lower bound for the joint span of ordinary pairs and differences of shifted pairs. The raw
widths are `n, m` with opposite widths `nOther, mOther`, the shift images have ranks `p, r`, and
`a ≤ p`, `b ≤ r` image directions are kept. With `full`, all image directions are kept and the
budget is the sum of the two rank-stratum costs. The trial ranks run from `lower`, and a trial is
accepted when both the individual count and the grouped counts of linear conditions fit in the
budget. -/
def augmented (n m nOther mOther p r a b lower : ℕ) (full : Bool) : ℕ :=
  let f := n - p
  let g := m - r
  let height := f + a
  let width := g + b
  if height = 0 ∨ width = 0 ∨ (!full && (a == 0 || b == 0)) then lower else
  let chartCost := f * (p - a) + g * (r - b)
  let budget := if full then p * (n + nOther - p) + r * (m + mOther - r)
    else f * p + a * nOther + g * r + b * mOther
  let maxGroup := if full then min (min n m) 8 else min (min a b) 8
  let quotient (k : ℕ) : ℕ := ordinary (q - k) (n - k) (m - k) (height - k) (width - k) chartCost
  let directions := a + b + 1 + quotient 1 - (if f = 0 then 1 else 0) - (if g = 0 then 1 else 0)
  let sMax := min q (height * width)
  let rhoTwo : Option ℕ := if 2 ≤ maxGroup then some (quotient 2) else none
  let groups := (List.range' 2 (maxGroup - 1)).map fun k => (k, quotient k, overlapPenalty k f g)
  let limit := if full then min (min (height * width) (lower + q)) (2 * q)
    else min (height * width) (2 * q)
  let trial (rank : ℕ) : Bool :=
    let remaining := q + lower - rank
    let gain := match rhoTwo with
      | some ρ => (rank + ρ + 1 - 2 * sMax) / 2
      | none => 0
    let conditions := (if 0 < remaining then directions - rank else 0) +
      (remaining - 1) * (directions + gain - rank)
    let conditions := groups.foldl (fun acc kρπ =>
      max acc (remaining / kρπ.1 * (kρπ.1 * (a + b) + kρπ.2.1 - rank - kρπ.2.2))) conditions
    decide (conditions ≤ budget)
  ((List.range' lower (limit - lower)).find? trial).getD limit

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
