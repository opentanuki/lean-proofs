import Catalogue.Support.Loops
import OpenTanuki.Structures.LoopVarieties

/-! Rows of the censuses of small quasigroups and loops.

A census row stores a table of order `n` as one number `W` whose bytes, from the least significant
byte, are the entries row by row: `bytesTable n W` is that table on `Fin n`, and `entry n W a b` is
its entry in row `a` and column `b` as a number. Every check below reads the entries as numbers, so
that the kernel evaluates it quickly, and the checks that define a structure come with a theorem
that transfers them to the table:

* `TableRow.checkBytes` checks that every byte is below `n` and that `W` has no further bytes, so
  that the table is exactly the stored one;
* `TableRow.checkLatin` checks the Latin property in `n³` steps and gives `OpTable.checkLatin`,
  hence a quasigroup (`TableRow.quasigroup`), and with `TableRow.checkIdentity`, which checks that
  `0` is a two-sided identity, a loop (`TableRow.loop`);
* `DivisionRow` stores in addition the tables of the left and right divisions, and
  `DivisionRow.checkLoop` checks the four division identities and the identity `0` in `n²` steps,
  which gives a loop (`DivisionRow.loop`);
* `checkMoufang` checks the Moufang identity `(xy)(zx) = x((yz)x)` in `n³` steps and gives
  `IsMoufangLoop`, `checkNonassociative` finds a triple with `(xy)z ≠ x(yz)`, `checkSteiner` checks
  `xy = yx`, `xx = 0`, and `x(xy) = y`, and `DivisionRow.checkAutomorphic` checks that the maps
  `T(x) = L_x⁻¹R_x`, `L(x,y) = L_{yx}⁻¹L_yL_x`, and `R(x,y) = R_{xy}⁻¹R_yR_x`, which generate the
  inner mapping group, are automorphisms;
* `profile n W loop deep` is an isomorphism invariant of the table: the order `n` and the sorted list
  of the counts attached to each element `x` (the number of `y` with `xy = yx`, with `yy = x`, with
  `(xy)x = x(yx)`, with `x(xy) = (xx)y`, with `(yx)x = y(xx)`, with `(xy)y = x`, with `y(yx) = x`, and
  with `x(yx) = y`), preceded for a loop with identity
  `0` by the length of the cycle of `0` under right multiplication by `x`, and followed when `deep`
  holds by the numbers of associative triples with `x` in each of the three places. -/

namespace Catalogue.Census

open OpenTanuki Structures

/-! ### Tables stored in the bytes of a number -/

/-- The order `n` is positive when `Fin (n * n)` has an element. -/
theorem order_pos {n : ℕ} (k : Fin (n * n)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exact absurd k.isLt (Nat.not_lt_zero _)
  · exact h

/-- The table on `Fin n` whose entry in row `i` and column `j` is the byte of `W` at the position
`n i + j`, counted from the least significant byte, reduced modulo `n`:
`(W >>> 8(n i + j)) % 256 % n`. -/
def bytesTable (n W : ℕ) : OpTable n :=
  Structures.OpTable.ofIndexed fun k => ⟨(W >>> (8 * k.val)) % 256 % n, Nat.mod_lt _ (order_pos k)⟩

/-- The entry in row `a` and column `b` of the table `bytesTable n W`, as a number. -/
def entry (n W a b : ℕ) : ℕ := (W >>> (8 * (b + n * a))) % 256 % n

/-- The entries of `bytesTable n W` are given by `entry`. -/
@[simp] theorem bytesTable_get_val (n W : ℕ) (a b : Fin n) :
    ((bytesTable n W).get a b).val = entry n W a.val b.val := rfl

/-- Check `p i` for every `i < k`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allBelow p k && p k

/-- `allBelow p k` gives `p i` for every `i < k`. -/
theorem allBelow_spec {p : ℕ → Bool} : ∀ {k : ℕ}, allBelow p k = true → ∀ i < k, p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    have h' := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact allBelow_spec h'.1 i hi
    · exact h'.2

/-- Whether `p i` holds for some `i < k`. -/
def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => anyBelow p k || p k

/-- `anyBelow p k` gives some `i < k` with `p i`. -/
theorem anyBelow_spec {p : ℕ → Bool} : ∀ {k : ℕ}, anyBelow p k = true → ∃ i < k, p i = true
  | 0, h => absurd h Bool.false_ne_true
  | k + 1, h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨i, hi, hp⟩ := anyBelow_spec h
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · exact ⟨k, Nat.lt_succ_self k, h⟩

/-- The number of `i < k` with `p i`. -/
def countBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countBelow p k + if p k then 1 else 0

/-- The sum of `f i` over `i < k`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumBelow f k + f k

/-- Check that every byte of `W` below position `n²` is below `n` and that `W` has no byte at a
position `n²` or higher. -/
def bytesInRange (n W : ℕ) : Bool :=
  allBelow (fun k => decide ((W >>> (8 * k)) % 256 < n)) (n * n) && W >>> (8 * (n * n)) == 0

/-- Check the Latin property of `bytesTable n W`: distinct columns give distinct entries in every
row, and distinct rows give distinct entries in every column. -/
def latin (n W : ℕ) : Bool :=
  allBelow (fun a => allBelow (fun b => allBelow (fun c =>
    (entry n W a b != entry n W a c || b == c) && (entry n W b a != entry n W c a || b == c)) n) n) n

/-- The numeric Latin check gives the Latin check of the table. -/
theorem checkLatin_of_latin {n W : ℕ} (h : latin n W = true) : (bytesTable n W).checkLatin = true := by
  refine Structures.OpTable.all_eq_true.mpr fun a => Structures.OpTable.all_eq_true.mpr fun b =>
    Structures.OpTable.all_eq_true.mpr fun c => ?_
  have habc := allBelow_spec (allBelow_spec (allBelow_spec h a.val a.isLt) b.val b.isLt) c.val c.isLt
  simp only [Bool.and_eq_true_iff, Bool.or_eq_true_iff, bne_iff_ne, ne_eq, beq_iff_eq] at habc
  refine decide_eq_true ⟨fun hbc => Fin.ext ?_, fun hbc => Fin.ext ?_⟩
  · have hv := congrArg Fin.val hbc
    simp only [bytesTable_get_val] at hv
    exact habc.1.resolve_left (not_not.mpr hv)
  · have hv := congrArg Fin.val hbc
    simp only [bytesTable_get_val] at hv
    exact habc.2.resolve_left (not_not.mpr hv)

/-- Check that `0` is a two-sided identity of `bytesTable n W`, and that `n` is positive. -/
def identityZero (n W : ℕ) : Bool :=
  decide (0 < n) && allBelow (fun a => entry n W 0 a == a && entry n W a 0 == a) n

/-- The element `0` of a table that passes `identityZero`. -/
def zeroOf {n W : ℕ} (h : identityZero n W = true) : (bytesTable n W).Carrier :=
  ⟨0, of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩

/-- The numeric identity check gives the identity check of the element `0`. -/
theorem checkIdentity_of_identityZero {n W : ℕ} (h : identityZero n W = true) :
    (bytesTable n W).checkIdentity (zeroOf h) = true := by
  refine Structures.OpTable.all_eq_true.mpr fun a => ?_
  have ha := allBelow_spec (Bool.and_eq_true_iff.mp h).2 a.val a.isLt
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at ha
  exact decide_eq_true ⟨Fin.ext (by simpa [zeroOf] using ha.1), Fin.ext (by simpa [zeroOf] using ha.2)⟩

/-- Check the Moufang identity `(xy)(zx) = x((yz)x)` of `bytesTable n W` at every triple. -/
def moufang (n W : ℕ) : Bool :=
  allBelow (fun x => allBelow (fun y => allBelow (fun z =>
    entry n W (entry n W x y) (entry n W z x) == entry n W x (entry n W (entry n W y z) x)) n) n) n

/-- Find a triple with `(xy)z ≠ x(yz)` in `bytesTable n W`. -/
def nonassociative (n W : ℕ) : Bool :=
  anyBelow (fun x => anyBelow (fun y => anyBelow (fun z =>
    entry n W (entry n W x y) z != entry n W x (entry n W y z)) n) n) n

/-- Check `xy = yx`, `xx = 0`, and `x(xy) = y` in `bytesTable n W` at every pair. -/
def steiner (n W : ℕ) : Bool :=
  allBelow (fun x => entry n W x x == 0 && allBelow (fun y =>
    entry n W x y == entry n W y x && entry n W x (entry n W x y) == y) n) n

/-! ### An isomorphism invariant -/

/-- Lexicographic comparison of lists of numbers. -/
def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLe as bs)

/-- Insert a list into a list of lists sorted by `lexLe`. -/
def insertSorted (x : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [x]
  | y :: ys => if lexLe x y then x :: y :: ys else y :: insertSorted x ys

/-- Insertion sort by `lexLe`. -/
def sortLists : List (List ℕ) → List (List ℕ)
  | [] => []
  | x :: xs => insertSorted x (sortLists xs)

/-- The length of the cycle of `c` under right multiplication by `x`, searched for `fuel` steps
from the step number `k`: `0` when the cycle is not closed in time. -/
def cycleAux (n W x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, k, c => if entry n W c x == 0 then k else cycleAux n W x fuel (k + 1) (entry n W c x)

/-- The counts attached to the element `x` in `profile`. -/
def elementCounts (n W : ℕ) (loop deep : Bool) (x : ℕ) : List ℕ :=
  let e := entry n W
  (if loop then [cycleAux n W x n 1 0] else []) ++
    [countBelow (fun y => e x y == e y x) n, countBelow (fun y => e y y == x) n,
      countBelow (fun y => e (e x y) x == e x (e y x)) n,
      countBelow (fun y => e x (e x y) == e (e x x) y) n,
      countBelow (fun y => e (e y x) x == e y (e x x)) n,
      countBelow (fun y => e (e x y) y == x) n, countBelow (fun y => e y (e y x) == x) n,
      countBelow (fun y => e x (e y x) == y) n] ++
    (if deep then
      [sumBelow (fun y => countBelow (fun z => e (e x y) z == e x (e y z)) n) n,
        sumBelow (fun y => countBelow (fun z => e (e y x) z == e y (e x z)) n) n,
        sumBelow (fun y => countBelow (fun z => e (e y z) x == e y (e z x)) n) n]
    else [])

/-- An isomorphism invariant of `bytesTable n W`: the order and the sorted list of the counts of
the elements. With `loop`, the table must be a loop with identity `0`. -/
def profile (n W : ℕ) (loop deep : Bool) : ℕ × List (List ℕ) :=
  (n, sortLists ((List.range n).map (elementCounts n W loop deep)))

/-! ### Rows with one table -/

/-- A row of a census: a table of order `order` stored in the bytes of the number `bytes`. -/
structure TableRow where
  /-- The order of the table. -/
  order : ℕ
  /-- The entries, one byte each, row by row from the least significant byte. -/
  bytes : ℕ
  deriving DecidableEq

namespace TableRow

/-- The table of a row. -/
def table (r : TableRow) : OpTable r.order := bytesTable r.order r.bytes

/-- Check that the bytes of a row are exactly the entries of its table. -/
def checkBytes (r : TableRow) : Bool := bytesInRange r.order r.bytes

/-- Check that the table of a row is a Latin square. -/
def checkLatin (r : TableRow) : Bool := latin r.order r.bytes

/-- Check that `0` is a two-sided identity of the table of a row. -/
def checkIdentity (r : TableRow) : Bool := identityZero r.order r.bytes

/-- The quasigroup of a row whose table is a Latin square. -/
@[instance_reducible] def quasigroup (r : TableRow) (h : r.checkLatin = true) :
    Quasigroup r.table.Carrier :=
  r.table.quasigroup (checkLatin_of_latin h)

/-- The loop of a row whose table is a Latin square with the identity `0`. -/
@[instance_reducible] def loop (r : TableRow) (hl : r.checkLatin = true)
    (he : r.checkIdentity = true) : Loop r.table.Carrier :=
  r.table.loop (checkLatin_of_latin hl) (zeroOf he) (checkIdentity_of_identityZero he)

end TableRow

/-! ### Rows with the tables of the divisions -/

/-- A row of a census of loops with the tables of the product and of the two divisions, each stored
in the bytes of a number as in `TableRow`. -/
structure DivisionRow where
  /-- The order of the loop. -/
  order : ℕ
  /-- The table of the product. -/
  mul : ℕ
  /-- The table of the left division `x \ y`, the element `z` with `x z = y`. -/
  ldiv : ℕ
  /-- The table of the right division `x / y`, the element `z` with `z y = x`. -/
  rdiv : ℕ
  deriving DecidableEq

namespace DivisionRow

/-- The table of the product of a row. -/
def table (r : DivisionRow) : OpTable r.order := bytesTable r.order r.mul

/-- The table of the left division of a row. -/
def ldivTable (r : DivisionRow) : OpTable r.order := bytesTable r.order r.ldiv

/-- The table of the right division of a row. -/
def rdivTable (r : DivisionRow) : OpTable r.order := bytesTable r.order r.rdiv

/-- Check that the bytes of the three tables of a row are exactly their entries. -/
def checkBytes (r : DivisionRow) : Bool :=
  bytesInRange r.order r.mul && bytesInRange r.order r.ldiv && bytesInRange r.order r.rdiv

/-- The four division identities at the entries `a` and `b`, read as numbers. -/
def divisionsAt (r : DivisionRow) (a b : ℕ) : Bool :=
  entry r.order r.mul a (entry r.order r.ldiv a b) == b &&
    entry r.order r.ldiv a (entry r.order r.mul a b) == b &&
    entry r.order r.mul (entry r.order r.rdiv a b) b == a &&
    entry r.order r.rdiv (entry r.order r.mul a b) b == a

/-- Check the four division identities at every pair of entries and that `0` is a two-sided
identity of the product. -/
def checkLoop (r : DivisionRow) : Bool :=
  allBelow (fun a => allBelow (divisionsAt r a) r.order) r.order && identityZero r.order r.mul

/-- The numeric check gives the division check of the three tables. -/
theorem checkDivisions_of_checkLoop {r : DivisionRow} (h : r.checkLoop = true) :
    OpTable.checkDivisions r.table r.ldivTable r.rdivTable = true := by
  have h' := (Bool.and_eq_true_iff.mp h).1
  refine OpTable.checkDivisions_of_rows fun a => Structures.OpTable.all_eq_true.mpr fun b => ?_
  have hab := allBelow_spec (allBelow_spec h' a.val a.isLt) b.val b.isLt
  simp only [divisionsAt, Bool.and_eq_true_iff, beq_iff_eq] at hab
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hab
  exact decide_eq_true ⟨Fin.ext (by simpa [table, ldivTable] using h1),
    Fin.ext (by simpa [table, ldivTable] using h2), Fin.ext (by simpa [table, rdivTable] using h3),
    Fin.ext (by simpa [table, rdivTable] using h4)⟩

/-- The loop of a row that passes `checkLoop`, with identity `0`. -/
@[instance_reducible] def loop (r : DivisionRow) (h : r.checkLoop = true) : Loop r.table.Carrier :=
  OpTable.loopOfDivisions r.table r.ldivTable r.rdivTable (checkDivisions_of_checkLoop h)
    (zeroOf (Bool.and_eq_true_iff.mp h).2) (checkIdentity_of_identityZero _)

/-- Check the Moufang identity of the product of a row. -/
def checkMoufang (r : DivisionRow) : Bool := moufang r.order r.mul

/-- The loop of a row that passes `checkMoufang` is a Moufang loop. -/
theorem isMoufangLoop (r : DivisionRow) (h : r.checkLoop = true) (hm : r.checkMoufang = true) :
    @IsMoufangLoop r.table.Carrier (r.loop h) := by
  let _ : Loop r.table.Carrier := r.loop h
  refine ⟨fun x y z => Fin.ext ?_⟩
  have hxyz := allBelow_spec (allBelow_spec (allBelow_spec hm x.val x.isLt) y.val y.isLt) z.val z.isLt
  simp only [beq_iff_eq] at hxyz
  change ((r.table.get (r.table.get x y) (r.table.get z x)).val) =
    (r.table.get x (r.table.get (r.table.get y z) x)).val
  exact hxyz

/-- Find a triple at which the product of a row is not associative. -/
def checkNonassociative (r : DivisionRow) : Bool := nonassociative r.order r.mul

/-- The left division of a row as a map of numbers. -/
def ld (r : DivisionRow) (a b : ℕ) : ℕ := entry r.order r.ldiv a b

/-- The right division of a row as a map of numbers. -/
def rd (r : DivisionRow) (a b : ℕ) : ℕ := entry r.order r.rdiv a b

/-- Whether the map `g` of numbers below the order preserves the product of a row. -/
def preserves (r : DivisionRow) (g : ℕ → ℕ) : Bool :=
  allBelow (fun u => allBelow (fun v =>
    g (entry r.order r.mul u v) == entry r.order r.mul (g u) (g v)) r.order) r.order

/-- Check that the inner mappings `T(x) : z ↦ x \ (z x)`, `L(x, y) : z ↦ (y x) \ (y (x z))`, and
`R(x, y) : z ↦ ((z x) y) / (x y)` preserve the product of a row; they generate the inner mapping
group, so the check says that the loop is automorphic. -/
def checkAutomorphic (r : DivisionRow) : Bool :=
  let m := entry r.order r.mul
  allBelow (fun x => r.preserves (fun z => r.ld x (m z x)) && allBelow (fun y =>
    r.preserves (fun z => r.ld (m y x) (m y (m x z))) &&
      r.preserves (fun z => r.rd (m (m z x) y) (m x y))) r.order) r.order

end DivisionRow

end Catalogue.Census
