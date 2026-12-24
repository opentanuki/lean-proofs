import Catalogue.Support.Census
import Catalogue.InverseSemigroups

/-! Checks of the censuses of small magmas, semigroups, monoids, and inverse semigroups.

The rows are the `TableRow`s of `Catalogue.Support.Census`: a table of order `n` stored in the bytes
of one number `W`, the entry in row `a` and column `b` being byte `n a + b` from the least
significant byte. Every check reads the entries as numbers, so that the kernel evaluates it quickly,
and comes with a theorem that transfers it to the table `bytesTable n W`:

* `associative` checks `(xy)z = x(yz)` in `n³` steps and gives `OpTable.checkAssociative`, hence a
  semigroup (`TableRow.semigroup`);
* `hasIdentity` finds a two-sided identity and gives the property `unital`;
* `inverse` checks that every `x` has exactly one `y` with `xyx = x` and `yxy = y`, which with
  `associative` gives `IsInverseSemigroup`;
* `TableRow.checkSemigroup`, `TableRow.checkMonoid`, and `TableRow.checkInverseSemigroup` combine
  these checks for the rows of the three censuses.

`invariant anti r` is an invariant of the table of a row under isomorphism, and with `anti` also
under anti-isomorphism (reversal of the product): one round of refinement of a colouring of the
elements by counts, summed over all elements. The rows of a census are listed in increasing order
of the invariant, and `nodup_map_of_ascendingBy` turns the check `ascendingBy` of this order into
the statement that the invariant takes distinct values on the rows, so that no two rows are
isomorphic (or anti-isomorphic). A census is checked in chunks of a few rows, one theorem each, and
`ascendingBy_append` and `lastBy_append` join the chunks. -/

namespace Catalogue.Census

open OpenTanuki Structures

/-- Check `(xy)z = x(yz)` in `bytesTable n W` at every triple. -/
def associative (n W : ℕ) : Bool :=
  allBelow (fun x => allBelow (fun y => allBelow (fun z =>
    entry n W (entry n W x y) z == entry n W x (entry n W y z)) n) n) n

/-- The numeric associativity check gives the associativity check of the table. -/
theorem checkAssociative_of_associative {n W : ℕ} (h : associative n W = true) :
    (bytesTable n W).checkAssociative = true := by
  refine Structures.OpTable.all_eq_true.mpr fun a => Structures.OpTable.all_eq_true.mpr fun b =>
    Structures.OpTable.all_eq_true.mpr fun c => ?_
  have habc := allBelow_spec (allBelow_spec (allBelow_spec h a.val a.isLt) b.val b.isLt) c.val c.isLt
  simp only [beq_iff_eq] at habc
  exact decide_eq_true (Fin.ext (by simpa only [bytesTable_get_val] using habc))

/-- Find an element `e` of `bytesTable n W` with `ea = a` and `ae = a` for every `a`. -/
def hasIdentity (n W : ℕ) : Bool :=
  anyBelow (fun e => allBelow (fun a => entry n W e a == a && entry n W a e == a) n) n

/-- A table that passes `hasIdentity` has the property `unital`. -/
theorem isUnital_of_hasIdentity {n W : ℕ} (h : hasIdentity n W = true) :
    Catalogue.Properties.IsUnital (bytesTable n W).Carrier := by
  obtain ⟨e, he, hall⟩ := anyBelow_spec h
  refine ⟨⟨(⟨e, he⟩ : Fin n), fun a => ?_⟩⟩
  have ha := allBelow_spec hall a.val a.isLt
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at ha
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · change entry n W e a.val = a.val
    exact ha.1
  · change entry n W a.val e = a.val
    exact ha.2

/-- `y` is an inverse of `x` in `bytesTable n W`: `(xy)x = x` and `(yx)y = y`. -/
def inverseAt (n W x y : ℕ) : Bool :=
  entry n W (entry n W x y) x == x && entry n W (entry n W y x) y == y

/-- Check that every element `x` of `bytesTable n W` has exactly one inverse `y`: some `y` is an
inverse of `x`, and every inverse `z` of `x` equals `y`. -/
def inverse (n W : ℕ) : Bool :=
  allBelow (fun x => anyBelow (fun y => inverseAt n W x y &&
    allBelow (fun z => !inverseAt n W x z || z == y) n) n) n

/-- The numeric reading of `inverseAt` for elements of the table. -/
theorem inverseAt_iff {n W : ℕ} (x y : Fin n) :
    inverseAt n W x.val y.val = true ↔
      (bytesTable n W).get ((bytesTable n W).get x y) x = x ∧
        (bytesTable n W).get ((bytesTable n W).get y x) y = y := by
  simp only [inverseAt, Bool.and_eq_true_iff, beq_iff_eq, Fin.ext_iff, bytesTable_get_val]

/-- The semigroup of an associative table. -/
@[instance_reducible] def semigroupOf {n W : ℕ} (h : associative n W = true) :
    Semigroup (bytesTable n W).Carrier :=
  (bytesTable n W).semigroup (checkAssociative_of_associative h)

/-- An associative table that passes `inverse` is an inverse semigroup. -/
theorem isInverseSemigroup_of_inverse {n W : ℕ} (ha : associative n W = true)
    (h : inverse n W = true) :
    @IsInverseSemigroup (bytesTable n W).Carrier (semigroupOf ha) := by
  intro x
  obtain ⟨y, hy, hxy⟩ := anyBelow_spec (allBelow_spec h x.val x.isLt)
  rw [Bool.and_eq_true_iff] at hxy
  refine ⟨(⟨y, hy⟩ : Fin n), (inverseAt_iff x ⟨y, hy⟩).mp hxy.1, fun z hz => ?_⟩
  have hzy := allBelow_spec hxy.2 z.val z.isLt
  rw [Bool.or_eq_true_iff, Bool.not_eq_true', beq_iff_eq] at hzy
  rcases hzy with hzy | hzy
  · have hz' : inverseAt n W x.val z.val = true := (inverseAt_iff x z).mpr hz
    exact absurd (hz'.symm.trans hzy) (by decide)
  · exact Fin.ext hzy

namespace TableRow

/-- Check that the table of a row is associative. -/
def checkAssociative (r : TableRow) : Bool := associative r.order r.bytes

/-- Check that the table of a row has a two-sided identity. -/
def checkUnital (r : TableRow) : Bool := hasIdentity r.order r.bytes

/-- Check that every element of the table of a row has exactly one inverse. -/
def checkInverse (r : TableRow) : Bool := inverse r.order r.bytes

/-- The semigroup of a row whose table is associative. -/
@[instance_reducible] def semigroup (r : TableRow) (h : r.checkAssociative = true) :
    Semigroup r.table.Carrier :=
  semigroupOf h

/-- A row that passes `checkUnital` has the property `unital`. -/
theorem isUnital (r : TableRow) (h : r.checkUnital = true) :
    Catalogue.Properties.IsUnital r.table.Carrier :=
  isUnital_of_hasIdentity h

/-- An associative row that passes `checkInverse` is an inverse semigroup. -/
theorem isInverseSemigroup (r : TableRow) (ha : r.checkAssociative = true)
    (h : r.checkInverse = true) : @IsInverseSemigroup r.table.Carrier (r.semigroup ha) :=
  isInverseSemigroup_of_inverse ha h

/-- The checks of a row of a census of semigroups: its bytes are its entries and it is
associative. -/
def checkSemigroup (r : TableRow) : Bool := r.checkBytes && r.checkAssociative

/-- The checks of a row of a census of monoids: those of a semigroup and a two-sided identity. -/
def checkMonoid (r : TableRow) : Bool := r.checkSemigroup && r.checkUnital

/-- The checks of a row of a census of inverse semigroups: those of a semigroup and exactly one
inverse for every element. -/
def checkInverseSemigroup (r : TableRow) : Bool := r.checkSemigroup && r.checkInverse

end TableRow

end Catalogue.Census

/-! ### An invariant under isomorphism and anti-isomorphism -/

namespace Catalogue.Census

/-- The product of `bytesTable n W` as a map of numbers, reversed to `(a, b) ↦ ba` when `op`
holds. -/
def mulOp (n W : ℕ) (op : Bool) (a b : ℕ) : ℕ := if op then entry n W b a else entry n W a b

/-- The colour of the element `x` for the product `mulOp n W op`: the counts, read as base-64
digits, of whether `xx = x`, of the `y` with `yy = x`, of the pairs `(y, z)` with `yz = x`, of
the `y` with `xy = yx`, with `(xy)x = x`, with `xy = x`, with `xy = y`, with `yx = x`, and with
`yx = y`, and of the distinct products `xy` and the distinct products `yx`. -/
def colour (n W : ℕ) (op : Bool) (x : ℕ) : ℕ :=
  let m := mulOp n W op
  [if m x x == x then 1 else 0, countBelow (fun y => m y y == x) n,
    sumBelow (fun y => countBelow (fun z => m y z == x) n) n,
    countBelow (fun y => m x y == m y x) n, countBelow (fun y => m (m x y) x == x) n,
    countBelow (fun y => m x y == x) n, countBelow (fun y => m x y == y) n,
    countBelow (fun y => m y x == x) n, countBelow (fun y => m y x == y) n,
    countBelow (fun z => anyBelow (fun y => m x y == z) n) n,
    countBelow (fun z => anyBelow (fun y => m y x == z) n) n].foldl (fun c v => c * 64 + v) 0

/-- The colours of all elements packed into one number, `72` bits each, so that the kernel
computes them once. -/
def colours (n W : ℕ) (op : Bool) : ℕ := sumBelow (fun x => colour n W op x <<< (72 * x)) n

/-- The colour of the element `x` read from the packed colours `C`. -/
def colourAt (C x : ℕ) : ℕ := (C >>> (72 * x)) % 2 ^ 72

/-- The Mersenne prime `2⁶¹ - 1`, the modulus of `refined` and `invariantOne`. -/
def invariantModulus : ℕ := 2 ^ 61 - 1

/-- One round of refinement of the colour of `x`: its colour and the sum, over all `y`, of a
square of a combination of the colours of `y`, `xy`, and `yx`. -/
def refined (n W : ℕ) (op : Bool) (x : ℕ) : ℕ :=
  let C := colours n W op
  let m := mulOp n W op
  (colourAt C x * 1000003 + sumBelow (fun y =>
    (colourAt C y * 7 + colourAt C (m x y) * 131 + colourAt C (m y x) * 1009) ^ 2) n) %
      invariantModulus

/-- The order `n` plus `16` times the sum over the elements of the squares of their refined
colours, for the product `mulOp n W op`. -/
def invariantOne (n W : ℕ) (op : Bool) : ℕ :=
  n + 16 * (sumBelow (fun x => refined n W op x * refined n W op x % invariantModulus) n %
    invariantModulus)

/-- An invariant of the table of a row. It is built from counts over all elements and sums over
all elements, so it does not change when the elements are renumbered, and rows with distinct
values are not isomorphic. With `anti` it is the smaller of the values for the product and for the
reversed product, so that it does not change either when the product is reversed, and rows with
distinct values are neither isomorphic nor anti-isomorphic. -/
def invariant (anti : Bool) (r : TableRow) : ℕ :=
  if anti then min (invariantOne r.order r.bytes false) (invariantOne r.order r.bytes true)
  else invariantOne r.order r.bytes false

end Catalogue.Census

/-! ### Distinct values from an increasing order -/

namespace Catalogue.Census

variable (f : TableRow → ℕ)

/-- The values of `f` on the rows of a list exceed `b` and increase strictly along the list. -/
def ascendingBy : ℕ → List TableRow → Bool
  | _, [] => true
  | b, r :: rs => decide (b < f r) && ascendingBy (f r) rs

/-- The value of `f` on the last row of a list, or `b` for the empty list. -/
def lastBy : ℕ → List TableRow → ℕ
  | b, [] => b
  | _, r :: rs => lastBy (f r) rs

/-- `ascendingBy` splits along an append at the last value of the first part. -/
theorem ascendingBy_append (b : ℕ) (l₁ l₂ : List TableRow) :
    ascendingBy f b (l₁ ++ l₂) = (ascendingBy f b l₁ && ascendingBy f (lastBy f b l₁) l₂) := by
  induction l₁ generalizing b with
  | nil => simp only [List.nil_append, ascendingBy, lastBy, Bool.true_and]
  | cons r rs ih => simp only [List.cons_append, ascendingBy, lastBy, ih, Bool.and_assoc]

/-- The last value of an append is the last value of the second part, started from the first. -/
theorem lastBy_append (b : ℕ) (l₁ l₂ : List TableRow) :
    lastBy f b (l₁ ++ l₂) = lastBy f (lastBy f b l₁) l₂ := by
  induction l₁ generalizing b with
  | nil => rfl
  | cons r rs ih => exact ih (f r)

variable {f}

/-- Every row of an ascending list has a value above the bound. -/
theorem lt_of_ascendingBy : ∀ {b : ℕ} {l : List TableRow}, ascendingBy f b l = true →
    ∀ r ∈ l, b < f r
  | _, [], _, r, hr => absurd hr List.not_mem_nil
  | _, s :: rs, h, r, hr => by
    rw [ascendingBy, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact lt_trans h.1 (lt_of_ascendingBy h.2 r hr)

/-- The values of `f` on the rows of an ascending list are pairwise distinct. -/
theorem nodup_map_of_ascendingBy : ∀ {b : ℕ} {l : List TableRow}, ascendingBy f b l = true →
    (l.map f).Nodup
  | _, [], _ => List.nodup_nil
  | _, s :: rs, h => by
    rw [ascendingBy, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨fun hs => ?_, nodup_map_of_ascendingBy h.2⟩
    obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
    exact lt_irrefl _ (hrs ▸ lt_of_ascendingBy h.2 r hr)

end Catalogue.Census
