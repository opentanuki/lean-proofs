import Catalogue.Support.CensusSemigroups
import Catalogue.Support.CensusOrder
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! Checks of the censuses of small racks and quandles and of the connected quandles of order less
than 48.

The operation is written `x ▷ y := x * y`, with the right translations `x ↦ x ▷ y` bijections, as in
`Catalogue.Properties.IsRack`. A table of order `n` is stored in the bytes of one number `W` as in
`Catalogue.Support.Census` (`entry n W x y` is `x ▷ y`), and every check reads the entries as numbers:

* `rightInjective` checks that every right translation is injective and `selfDistributive` checks
  `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)` at every triple, which give `IsRack` (`isRack_of`), and with
  `idempotentAll`, which checks `x ▷ x = x`, `IsQuandle` (`isQuandle_of`);
* a `ConnectedRow` stores in addition the table of the right division `x ◁ y`, the element `z` with
  `z ▷ y = x`, a list of generators, and two witnesses. `ConnectedRow.check` checks that the
  division inverts every right translation, that `x ▷ x = x`, that every generator `z` is
  distributive (`(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)` for all `x, y`), that every element is a generator or
  `u ▷ v` for two elements of smaller depth in the first witness, and that every element other than
  `0` is `a ▷ y` for an element `a` of smaller depth in the second witness. Since `u ▷ v` is
  distributive when `u` and `v` are (`distributive_mul`), every element is distributive, so the
  table is a rack, hence a quandle, and the second witness relates every element to `0`, so the
  quandle is connected (`ConnectedRow.isConnectedQuandle`). This needs about `n²` steps for each
  generator instead of the `n³` steps of `selfDistributive`. -/

namespace Catalogue.Census

open OpenTanuki Structures Catalogue.Properties

/-- An entry of a table of positive order is below the order. -/
theorem entry_lt {n : ℕ} (W a b : ℕ) (hn : 0 < n) : entry n W a b < n := Nat.mod_lt _ hn

/-- The product of `bytesTable n W` read as numbers. -/
theorem table_mul_val {n W : ℕ} (a b : (bytesTable n W).Carrier) :
    (a * b).val = entry n W a.val b.val := rfl

/-! ### Racks and quandles by checks at every triple -/

/-- Check that distinct rows of `bytesTable n W` give distinct entries in every column, so that every
right translation `x ↦ x ▷ y` is injective. -/
def rightInjective (n W : ℕ) : Bool :=
  allBelow (fun y => allBelow (fun a => allBelow (fun b =>
    entry n W a y != entry n W b y || a == b) n) n) n

/-- Check the right self-distributivity `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)` of `bytesTable n W` at every
triple. -/
def selfDistributive (n W : ℕ) : Bool :=
  allBelow (fun x => allBelow (fun y => allBelow (fun z =>
    entry n W (entry n W x y) z == entry n W (entry n W x z) (entry n W y z)) n) n) n

/-- Check `x ▷ x = x` in `bytesTable n W` for every `x`. -/
def idempotentAll (n W : ℕ) : Bool := allBelow (fun x => entry n W x x == x) n

/-- A table that passes `rightInjective` has bijective right translations. -/
theorem bijective_of_rightInjective {n W : ℕ} (h : rightInjective n W = true)
    (y : (bytesTable n W).Carrier) :
    Function.Bijective fun x : (bytesTable n W).Carrier => x * y := by
  have : Finite (bytesTable n W).Carrier := inferInstanceAs (Finite (Fin n))
  refine Finite.injective_iff_bijective.mp fun a b hab => ?_
  have hab' : entry n W a.val y.val = entry n W b.val y.val := congrArg Fin.val hab
  have hc := allBelow_spec (allBelow_spec (allBelow_spec h y.val y.isLt) a.val a.isLt) b.val b.isLt
  simp only [Bool.or_eq_true_iff, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  exact Fin.ext (hc.resolve_left (not_not.mpr hab'))

/-- A table that passes `rightInjective` and `selfDistributive` is a rack. -/
theorem isRack_of {n W : ℕ} (h1 : rightInjective n W = true) (h2 : selfDistributive n W = true) :
    IsRack (bytesTable n W).Carrier := by
  refine ⟨bijective_of_rightInjective h1, fun x y z => Fin.ext ?_⟩
  have hc := allBelow_spec (allBelow_spec (allBelow_spec h2 x.val x.isLt) y.val y.isLt) z.val z.isLt
  simp only [beq_iff_eq] at hc
  exact hc

/-- A table that passes `idempotentAll` is idempotent. -/
theorem isIdempotent_of {n W : ℕ} (h : idempotentAll n W = true) :
    IsIdempotent (bytesTable n W).Carrier := fun x => Fin.ext (by
  have hx := allBelow_spec h x.val x.isLt
  simp only [beq_iff_eq] at hx
  exact hx)

/-- A rack table that passes `idempotentAll` is a quandle. -/
theorem isQuandle_of {n W : ℕ} (h1 : rightInjective n W = true) (h2 : selfDistributive n W = true)
    (h3 : idempotentAll n W = true) : IsQuandle (bytesTable n W).Carrier :=
  ⟨isRack_of h1 h2, isIdempotent_of h3⟩

namespace TableRow

/-- The checks of a row of the census of racks: its bytes are its entries, every right translation
is injective, and the table is right self-distributive. -/
def checkRack (r : TableRow) : Bool :=
  r.checkBytes && rightInjective r.order r.bytes && selfDistributive r.order r.bytes

/-- The checks of a row of the census of quandles: those of a rack and `x ▷ x = x`. -/
def checkQuandle (r : TableRow) : Bool := r.checkRack && idempotentAll r.order r.bytes

/-- A row that passes `checkRack` is a rack. -/
theorem isRack (r : TableRow) (h : r.checkRack = true) : IsRack r.table.Carrier := by
  simp only [checkRack, Bool.and_eq_true_iff] at h
  exact isRack_of h.1.2 h.2

/-- A row that passes `checkQuandle` is a quandle. -/
theorem isQuandle (r : TableRow) (h : r.checkQuandle = true) : IsQuandle r.table.Carrier := by
  simp only [checkQuandle, checkRack, Bool.and_eq_true_iff] at h
  exact isQuandle_of h.1.1.2 h.1.2 h.2

end TableRow

/-! ### Connected quandles by generators and witnesses -/

/-- The byte of `W` at the position `k`, counted from the least significant byte. -/
def byteAt (W k : ℕ) : ℕ := (W >>> (8 * k)) % 256

/-- A row of the census of connected quandles. -/
structure ConnectedRow where
  /-- The order of the quandle. -/
  order : ℕ
  /-- The table of the product `x ▷ y`, stored as in `TableRow`. -/
  mul : ℕ
  /-- The table of the right division `x ◁ y`, the element `z` with `z ▷ y = x`. -/
  div : ℕ
  /-- Generators of the quandle. -/
  gens : List ℕ
  /-- For each element `b`, three bytes `u`, `v`, `d`: `b = u ▷ v` with `u` and `v` of smaller
  depth than `d`, or `d = 0` and `b` is a generator. -/
  genWitness : ℕ
  /-- For each element `b`, three bytes `a`, `y`, `d`: `b = a ▷ y` with `a` of smaller depth than `d`,
  or `b = 0`. -/
  connWitness : ℕ
  deriving DecidableEq

/-- The distributivity of the right translation by `z`: `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)` for all
`x, y` below `n`. -/
def Distributive (n W z : ℕ) : Prop :=
  ∀ x < n, ∀ y < n, entry n W (entry n W x y) z = entry n W (entry n W x z) (entry n W y z)

/-- Check `Distributive n W z`. -/
def distributiveAt (n W z : ℕ) : Bool :=
  allBelow (fun x => allBelow (fun y =>
    entry n W (entry n W x y) z == entry n W (entry n W x z) (entry n W y z)) n) n

theorem distributive_of {n W z : ℕ} (h : distributiveAt n W z = true) : Distributive n W z := by
  intro x hx y hy
  have hc := allBelow_spec (allBelow_spec h x hx) y hy
  simp only [beq_iff_eq] at hc
  exact hc

/-- The division `D` inverts every right translation of `W`: `(x ◁ y) ▷ y = x` and
`(x ▷ y) ◁ y = x`. -/
def divides (n W D : ℕ) : Bool :=
  allBelow (fun x => allBelow (fun y =>
    entry n W (entry n D x y) y == x && entry n D (entry n W x y) y == x) n) n

/-- `u ▷ v` is distributive when `u` and `v` are, for a table with a division. -/
theorem distributive_mul {n W D u v : ℕ} (hn : 0 < n) (hD : divides n W D = true) (hu : u < n)
    (hv : v < n) (du : Distributive n W u) (dv : Distributive n W v) :
    Distributive n W (entry n W u v) := by
  have hd : ∀ x < n, ∀ y < n, entry n W (entry n D x y) y = x ∧ entry n D (entry n W x y) y = x := by
    intro x hx y hy
    have hc := allBelow_spec (allBelow_spec hD x hx) y hy
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at hc
    exact hc
  have lt : ∀ a b, entry n W a b < n := fun a b => entry_lt W a b hn
  have ltD : ∀ a b, entry n D a b < n := fun a b => entry_lt D a b hn
  -- the right translation by `u ▷ v` is the translation by `u` conjugated by the one by `v`
  have step1 : ∀ a < n, entry n W a (entry n W u v) =
      entry n W (entry n W (entry n D a v) u) v := by
    intro a ha
    rw [dv _ (ltD a v) _ hu, (hd a ha v hv).1]
  -- the division by `v` is distributive
  have step2 : ∀ x < n, ∀ y < n, entry n D (entry n W x y) v =
      entry n W (entry n D x v) (entry n D y v) := by
    intro x hx y hy
    have h1 : entry n W (entry n W (entry n D x v) (entry n D y v)) v = entry n W x y := by
      rw [dv _ (ltD x v) _ (ltD y v), (hd x hx v hv).1, (hd y hy v hv).1]
    rw [← h1, (hd _ (lt _ _) v hv).2]
  intro x hx y hy
  rw [step1 _ (lt x y), step2 x hx y hy, du _ (ltD x v) _ (ltD y v), dv _ (lt _ _) _ (lt _ _),
    ← step1 x hx, ← step1 y hy]

namespace ConnectedRow

variable (r : ConnectedRow)

/-- The table of the product of a row. -/
def table : OpTable r.order := bytesTable r.order r.mul

/-- The depth of the element `b` in the first witness. -/
def gd (b : ℕ) : ℕ := byteAt r.genWitness (3 * b + 2)

/-- The depth of the element `b` in the second witness. -/
def cd (b : ℕ) : ℕ := byteAt r.connWitness (3 * b + 2)

/-- The first witness at the element `b`. -/
def genAt (b : ℕ) : Bool :=
  let u := byteAt r.genWitness (3 * b)
  let v := byteAt r.genWitness (3 * b + 1)
  (r.gd b == 0 && r.gens.any (· == b)) ||
    (decide (u < r.order) && decide (v < r.order) && entry r.order r.mul u v == b &&
      decide (r.gd u < r.gd b) && decide (r.gd v < r.gd b))

/-- The second witness at the element `b`. -/
def connAt (b : ℕ) : Bool :=
  let a := byteAt r.connWitness (3 * b)
  let y := byteAt r.connWitness (3 * b + 1)
  b == 0 || (decide (a < r.order) && decide (y < r.order) && entry r.order r.mul a y == b &&
    decide (r.cd a < r.cd b))

/-- The checks of a row of the census of connected quandles. -/
def check : Bool :=
  decide (0 < r.order) && bytesInRange r.order r.mul && bytesInRange r.order r.div &&
    divides r.order r.mul r.div && idempotentAll r.order r.mul &&
    r.gens.all (fun z => decide (z < r.order) && distributiveAt r.order r.mul z) &&
    allBelow r.genAt r.order && allBelow r.connAt r.order

variable {r}

theorem order_pos (h : r.check = true) : 0 < r.order := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

theorem divides_of (h : r.check = true) : divides r.order r.mul r.div = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact h.1.1.1.1.2

theorem idempotent_of (h : r.check = true) : idempotentAll r.order r.mul = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact h.1.1.1.2

theorem gens_of (h : r.check = true) :
    r.gens.all (fun z => decide (z < r.order) && distributiveAt r.order r.mul z) = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact h.1.1.2

theorem genAt_of (h : r.check = true) : allBelow r.genAt r.order = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact h.1.2

theorem connAt_of (h : r.check = true) : allBelow r.connAt r.order = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact h.2

/-- Every element of a row that passes `check` is distributive. -/
theorem distributive_all (h : r.check = true) : ∀ b < r.order, Distributive r.order r.mul b := by
  have hn := order_pos h
  suffices H : ∀ d, ∀ b < r.order, r.gd b ≤ d → Distributive r.order r.mul b from
    fun b hb => H _ b hb le_rfl
  intro d
  induction d with
  | zero =>
    intro b hb hd
    have hg := allBelow_spec (genAt_of h) b hb
    simp only [genAt, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true] at hg
    rcases hg with ⟨_, x, hx, hxb⟩ | ⟨⟨⟨⟨_, _⟩, _⟩, hlu⟩, _⟩
    · subst hxb
      have hz := List.all_eq_true.mp (gens_of h) x hx
      simp only [Bool.and_eq_true_iff] at hz
      exact distributive_of hz.2
    · exact absurd hd (by omega)
  | succ d ih =>
    intro b hb hd
    have hg := allBelow_spec (genAt_of h) b hb
    simp only [genAt, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true] at hg
    rcases hg with ⟨_, x, hx, hxb⟩ | ⟨⟨⟨⟨hu, hv⟩, hb'⟩, hlu⟩, hlv⟩
    · subst hxb
      have hz := List.all_eq_true.mp (gens_of h) x hx
      simp only [Bool.and_eq_true_iff] at hz
      exact distributive_of hz.2
    · rw [← hb']
      exact distributive_mul hn (divides_of h) hu hv (ih _ hu (by omega)) (ih _ hv (by omega))

/-- The right translations of a row that passes `check` are bijective. -/
theorem bijective (h : r.check = true) (y : r.table.Carrier) :
    Function.Bijective fun x : r.table.Carrier => x * y := by
  have : Finite r.table.Carrier := inferInstanceAs (Finite (Fin r.order))
  refine Finite.injective_iff_bijective.mp fun a b hab => ?_
  have hab' : entry r.order r.mul a.val y.val = entry r.order r.mul b.val y.val := congrArg Fin.val hab
  have hd := divides_of h
  have ha := allBelow_spec (allBelow_spec hd a.val a.isLt) y.val y.isLt
  have hb := allBelow_spec (allBelow_spec hd b.val b.isLt) y.val y.isLt
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at ha hb
  exact Fin.ext (by rw [← ha.2, hab', hb.2])

/-- A row that passes `check` is a quandle. -/
theorem isQuandle (h : r.check = true) : IsQuandle r.table.Carrier := by
  refine ⟨⟨bijective h, fun x y z => Fin.ext ?_⟩, isIdempotent_of (idempotent_of h)⟩
  exact distributive_all h z.val z.isLt x.val x.isLt y.val y.isLt

/-- A row that passes `check` is a connected quandle. -/
theorem isConnectedQuandle (h : r.check = true) : IsConnectedQuandle r.table.Carrier := by
  have hn := order_pos h
  let z0 : r.table.Carrier := ⟨0, hn⟩
  let rel := fun a b : r.table.Carrier => ∃ y, a * y = b
  suffices H : ∀ d, ∀ b : r.table.Carrier, r.cd b.val ≤ d → Relation.EqvGen rel z0 b by
    intro x z
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (H _ x le_rfl)) (H _ z le_rfl)
  intro d
  induction d with
  | zero =>
    intro b hd
    have hc := allBelow_spec (connAt_of h) b.val b.isLt
    simp only [connAt, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq,
      decide_eq_true_eq] at hc
    rcases hc with hb | ⟨_, hlt⟩
    · have : b = z0 := Fin.ext hb
      rw [this]
      exact Relation.EqvGen.refl _
    · exact absurd hd (by omega)
  | succ d ih =>
    intro b hd
    have hc := allBelow_spec (connAt_of h) b.val b.isLt
    simp only [connAt, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq,
      decide_eq_true_eq] at hc
    rcases hc with hb | ⟨⟨⟨ha, hy⟩, hab⟩, hlt⟩
    · have : b = z0 := Fin.ext hb
      rw [this]
      exact Relation.EqvGen.refl _
    · let a : r.table.Carrier := ⟨_, ha⟩
      let y : r.table.Carrier := ⟨_, hy⟩
      have hstep : rel a b := ⟨y, Fin.ext hab⟩
      have hda : r.cd a.val ≤ d := by
        show r.cd (byteAt r.connWitness (3 * b.val)) ≤ d
        omega
      exact Relation.EqvGen.trans _ _ _ (ih a hda) (Relation.EqvGen.rel _ _ hstep)

end ConnectedRow

/-! ### Isomorphism invariants -/

/-- The Mersenne prime `2⁶¹ - 1`, the modulus of the invariants. -/
def qModulus : ℕ := 2 ^ 61 - 1

/-- `R_x^k(y)`: the right translation by `x` applied `k` times to `y`. -/
def rpow (n W x : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => entry n W (rpow n W x k y) x

/-- `L_0^k(y)`: the left translation by `0` applied `k` times to `y`. -/
def lpow0 (n W : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => entry n W 0 (lpow0 n W k y)

/-- The least `s < n` with `p s`, or `n` if there is none. -/
def firstBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if firstBelow p k < k then firstBelow p k else if p k then k else k + 1

/-- The colour of the element `x` of `bytesTable n W`: counts read as base-128 digits, of the fixed
points of `R_x^k` for `k = 1, …, 8`, of the `y` with `x ▷ y = x`, with `y ▷ x = x ▷ y`, of the distinct
`x ▷ y`, of the `y` with `R_y = R_x`, with `R_y R_x = R_x R_y`, of the `y` with `R_y^k(x) = x` for
`k = 1, …, 8`, with `y ▷ y = x`, with `(y ▷ x) ▷ y = y`, with `x ▷ (x ▷ y) = (x ▷ y) ▷ (y ▷ x)`, with
`(x ▷ y) ▷ (y ▷ x) = x`, and of the pairs `(y, z)` with `(y ▷ x) ▷ (z ▷ y) = (y ▷ y) ▷ (y ▷ z)`, with
`(x ▷ y) ▷ (x ▷ x) = (x ▷ z) ▷ (z ▷ x)`, and with `(y ▷ x) ▷ y = (y ▷ z) ▷ (z ▷ y)`. -/
def qcolour (n W x : ℕ) : ℕ :=
  let e := entry n W
  ((List.range 8).map (fun k => countBelow (fun y => rpow n W x (k + 1) y == y) n) ++
    [countBelow (fun y => e x y == x) n,
     countBelow (fun y => e y x == e x y) n,
     countBelow (fun z => anyBelow (fun y => e x y == z) n) n,
     countBelow (fun y => allBelow (fun z => e z y == e z x) n) n,
     countBelow (fun y => allBelow (fun z => e (e z y) x == e (e z x) y) n) n] ++
    (List.range 8).map (fun k => countBelow (fun y => rpow n W y (k + 1) x == x) n) ++
    [countBelow (fun y => e y y == x) n,
     countBelow (fun y => e (e y x) y == y) n,
     countBelow (fun y => e x (e x y) == e (e x y) (e y x)) n,
     countBelow (fun y => e (e x y) (e y x) == x) n,
     sumBelow (fun y => countBelow (fun z => e (e y x) (e z y) == e (e y y) (e y z)) n) n,
     sumBelow (fun y => countBelow (fun z => e (e x y) (e x x) == e (e x z) (e z x)) n) n,
     sumBelow (fun y => countBelow (fun z => e (e y x) y == e (e y z) (e z y)) n) n]).foldl
    (fun c v => c * 128 + v) 0

/-- An invariant of the table of a row: the order plus `16` times the sum over the elements of the
squares of their colours modulo `qModulus`. It is built from counts over all elements and sums over
all elements, so it does not change when the elements are renumbered. -/
def qinvariant (r : TableRow) : ℕ :=
  r.order + 16 * (sumBelow (fun x => (qcolour r.order r.bytes x % qModulus) *
    (qcolour r.order r.bytes x % qModulus) % qModulus) r.order % qModulus)

/-- The steps `j` in the definition of `ConnectedRow.features`: the least `j ≤ fuel + 1` from the
start `j` with `m = target`, where each step replaces `m` by `(m ◁ 0) ▷ l`, or `0`. -/
def tsteps (n W D target l : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, j, m => if m == target then j else 0
  | f + 1, j, m => if m == target then j else tsteps n W D target l f (j + 1) (entry n W (entry n D m 0) l)

namespace ConnectedRow

/-- Counts that do not change when the elements of a connected quandle are renumbered: since the
inner automorphisms act transitively, every element can play the part of `0`. They are the numbers
of fixed points of `R_0^a L_0^b` for `0 ≤ a, b ≤ 6`, not both zero, and of `R_0^k` for `k = 7, …, 12`;
the numbers of `y` with `0 ▷ y = 0`, with `0 ▷ y = y ▷ 0`, with `(0 ▷ y) ▷ y = 0`, the number of distinct
`0 ▷ y`, and the numbers of `y` with `R_y = R_0` and with `R_y R_0 = R_0 R_y`; the numbers of pairs
`(x, y)` with `(x ▷ y) ▷ (y ▷ x) = (y ▷ x) ▷ (x ▷ y)`, with `x = (x ▷ y) ▷ (y ▷ x)`, with
`y ▷ (x ▷ y) = (x ▷ y) ▷ (y ▷ x)`, with `y ▷ (y ▷ x) = (y ▷ x) ▷ (x ▷ y)`, and with
`x ▷ y = (x ▷ y) ▷ (y ▷ x)`; and, when `L_0` is a bijection, the sum over `y ≠ 0` of `64 ^ j(y)`, where
`j(y)` is the least `j` with `j y = R_0(y)` for the addition `a + b := R_0⁻¹(a) ▷ L_0⁻¹(b)`. -/
def features (r : ConnectedRow) : List ℕ :=
  let n := r.order
  let e := entry n r.mul
  let img := countBelow (fun z => anyBelow (fun y => e 0 y == z) n) n
  ((List.range 49).filter (· != 0)).map (fun t =>
      countBelow (fun y => rpow n r.mul 0 (t % 7) (lpow0 n r.mul (t / 7) y) == y) n) ++
    (List.range 6).map (fun k => countBelow (fun y => rpow n r.mul 0 (k + 7) y == y) n) ++
    [countBelow (fun y => e 0 y == 0) n, countBelow (fun y => e 0 y == e y 0) n,
     countBelow (fun y => e (e 0 y) y == 0) n, img,
     countBelow (fun y => allBelow (fun z => e z y == e z 0) n) n,
     countBelow (fun y => allBelow (fun z => e (e z y) 0 == e (e z 0) y) n) n,
     sumBelow (fun x => countBelow (fun y => e (e x y) (e y x) == e (e y x) (e x y)) n) n,
     sumBelow (fun x => countBelow (fun y => x == e (e x y) (e y x)) n) n,
     sumBelow (fun x => countBelow (fun y => e y (e x y) == e (e x y) (e y x)) n) n,
     sumBelow (fun x => countBelow (fun y => e y (e y x) == e (e y x) (e x y)) n) n,
     sumBelow (fun x => countBelow (fun y => e x y == e (e x y) (e y x)) n) n,
     if img == n then
       sumBelow (fun y => if y == 0 then 0 else
         64 ^ tsteps n r.mul r.div (e y 0) (firstBelow (fun s => e 0 s == y) n) n 1 y) n
     else 0]

/-- The invariant of a connected quandle: the order plus `64` times the features read as base-4096
digits modulo `qModulus`. -/
def invariant (r : ConnectedRow) : ℕ :=
  r.order + 64 * (r.features.foldl (fun c v => c * 4096 + v) 0 % qModulus)

end ConnectedRow

end Catalogue.Census
