import Catalogue.Support.Census
import Catalogue.Support.CensusOrder
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Rows of the census of rings of order at most 31.

A row stores a finite ring by its additive group and its structure constants. The additive group is
`ℤ/m₀ × ⋯ × ℤ/m_{k-1}` with generators `g₀, …, g_{k-1}` (the list `mods`), and `consts` lists the
coefficients `c i j l` of `g_l` in `g_i g_j`, at the position `(i k + j) k + l`. The product of two
elements `x = ∑ xᵢ gᵢ` and `y = ∑ yⱼ gⱼ` has the coordinates `∑ᵢ ∑ⱼ xᵢ yⱼ c i j l` modulo `m_l`, with
`xᵢ` and `yⱼ` read as the numbers below `mᵢ` and `mⱼ` (`RingRow.mul`).

`RingRow.check` checks in `k³` and `k⁴` steps that every factor order is positive, that `consts` has
`k³` entries, each below the order of its factor, that `m_l` divides `mᵢ c i j l` and `mⱼ c i j l`, so
that the product does not depend on the numbers chosen for the coordinates, and that
`(gᵢ gⱼ) g_b = gᵢ (gⱼ g_b)` on the generators. These conditions make the product biadditive and
associative, so a row that passes the check is a ring, not necessarily commutative or with an
identity (`RingRow.nonUnitalRing`), of order `m₀ ⋯ m_{k-1}` (`RingRow.card_carrier`).

`RingRow.invariant` is an isomorphism invariant computed from the structure constants (see its
docstring). -/

namespace Catalogue.Census

open Finset

/-- A row of the census of rings: the orders of the cyclic factors of the additive group and the
structure constants. -/
structure RingRow where
  /-- The orders `m₀, …, m_{k-1}` of the generators of the additive group. -/
  mods : List ℕ
  /-- The coefficient of `g_l` in `g_i g_j` at the position `(i k + j) k + l`. -/
  consts : List ℕ
  deriving DecidableEq

namespace RingRow

variable (r : RingRow)

/-- The number of generators. -/
def k : ℕ := r.mods.length

/-- The order of the generator `gᵢ`, written as a successor so that `ZMod (r.m i)` is finite; it
equals the stored order when that is positive. -/
def m (i : ℕ) : ℕ := r.mods.getD i 1 - 1 + 1

/-- The structure constant `c i j l`, the coefficient of `g_l` in `g_i g_j`. -/
def c (i j l : ℕ) : ℕ := r.consts.getD ((i * r.k + j) * r.k + l) 0

instance (i : ℕ) : NeZero (r.m i) := ⟨Nat.succ_ne_zero _⟩

/-- The additive group `ℤ/m₀ × ⋯ × ℤ/m_{k-1}`. -/
def Carrier : Type := (i : Fin r.k) → ZMod (r.m i)

instance : AddCommGroup r.Carrier := inferInstanceAs (AddCommGroup ((i : Fin r.k) → ZMod (r.m i)))

instance : Fintype r.Carrier := inferInstanceAs (Fintype ((i : Fin r.k) → ZMod (r.m i)))

instance : DecidableEq r.Carrier := inferInstanceAs (DecidableEq ((i : Fin r.k) → ZMod (r.m i)))

/-- The product: the coordinate `l` of `x y` is `∑ᵢ ∑ⱼ xᵢ yⱼ c i j l` modulo `m_l`. -/
def mul (x y : r.Carrier) : r.Carrier := fun l =>
  ∑ i : Fin r.k, ∑ j : Fin r.k, (((x i).val * (y j).val * r.c i j l : ℕ) : ZMod (r.m l))

/-! ### Checks -/

/-- Check that every factor order is positive. -/
def checkMods : Bool := r.mods.all (fun x => decide (0 < x))

/-- Check that `consts` has `k³` entries and that each is below the order of its factor. -/
def checkEntries : Bool :=
  r.consts.length == r.k * r.k * r.k &&
    allBelow (fun i => allBelow (fun j => allBelow (fun l => decide (r.c i j l < r.m l)) r.k) r.k) r.k

/-- Check that `m_l` divides `mᵢ c i j l` and `mⱼ c i j l`. -/
def checkOrders : Bool :=
  allBelow (fun i => allBelow (fun j => allBelow (fun l =>
    r.m i * r.c i j l % r.m l == 0 && r.m j * r.c i j l % r.m l == 0) r.k) r.k) r.k

/-- Check `(gᵢ gⱼ) g_b = gᵢ (gⱼ g_b)`: `∑ₐ c i j a c a b l = ∑ₐ c j b a c i a l` modulo `m_l`. -/
def checkAssociative : Bool :=
  allBelow (fun i => allBelow (fun j => allBelow (fun b => allBelow (fun l =>
    sumBelow (fun a => r.c i j a * r.c a b l) r.k % r.m l ==
      sumBelow (fun a => r.c j b a * r.c i a l) r.k % r.m l) r.k) r.k) r.k) r.k

/-- The checks of a row of the census of rings. -/
def check : Bool := r.checkMods && r.checkEntries && r.checkOrders && r.checkAssociative

variable {r}

theorem checkOrders_spec (h : r.checkOrders = true) (i j l : Fin r.k) :
    r.m l ∣ r.m i * r.c i j l ∧ r.m l ∣ r.m j * r.c i j l := by
  have hc := allBelow_spec (allBelow_spec (allBelow_spec h i.val i.isLt) j.val j.isLt) l.val l.isLt
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at hc
  exact ⟨Nat.dvd_of_mod_eq_zero hc.1, Nat.dvd_of_mod_eq_zero hc.2⟩

theorem sumBelow_eq_sum (f : ℕ → ℕ) (n : ℕ) : sumBelow f n = ∑ a : Fin n, f a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, ih, Fin.sum_univ_castSucc]; rfl

theorem checkAssociative_spec (h : r.checkAssociative = true) (i j b l : Fin r.k) :
    ((∑ a : Fin r.k, r.c i j a * r.c a b l : ℕ) : ZMod (r.m l)) =
      ((∑ a : Fin r.k, r.c j b a * r.c i a l : ℕ) : ZMod (r.m l)) := by
  have hc := allBelow_spec (allBelow_spec (allBelow_spec (allBelow_spec h i.val i.isLt) j.val
    j.isLt) b.val b.isLt) l.val l.isLt
  simp only [beq_iff_eq, sumBelow_eq_sum] at hc
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hc

/-- Replacing a number by its residue modulo `M` does not change a product with `c` modulo `d`
when `d` divides `M c`. -/
theorem cast_mod_mul {M d : ℕ} (a c : ℕ) (h : d ∣ M * c) :
    (((a % M) * c : ℕ) : ZMod d) = ((a * c : ℕ) : ZMod d) := by
  have hz : ((M * c : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  calc (((a % M) * c : ℕ) : ZMod d)
      = (((a % M) * c : ℕ) : ZMod d) + ((M * c : ℕ) : ZMod d) * ((a / M : ℕ) : ZMod d) := by
        rw [hz, zero_mul, add_zero]
    _ = (((a % M + M * (a / M)) * c : ℕ) : ZMod d) := by push_cast; ring
    _ = ((a * c : ℕ) : ZMod d) := by rw [Nat.mod_add_div]

/-- Addition of elements of the additive group is coordinatewise. -/
theorem add_apply' (x y : r.Carrier) (i : Fin r.k) : (x + y) i = x i + y i := rfl

/-- The coordinate `l` of `x y` as a cast of a sum of numbers. -/
theorem mul_apply (x y : r.Carrier) (l : Fin r.k) :
    r.mul x y l = ((∑ i : Fin r.k, ∑ j : Fin r.k, (x i).val * (y j).val * r.c i j l : ℕ) :
      ZMod (r.m l)) := by
  simp only [mul, Nat.cast_sum]

theorem dvd_mul_mid {d M c : ℕ} (a : ℕ) (h : d ∣ M * c) : d ∣ M * (a * c) := by
  rw [mul_left_comm]
  exact Dvd.dvd.mul_left h a

/-- A coordinate read as a number is additive in a product with `t` modulo `d`, for `d` dividing
`M t`. -/
theorem cast_val_add {M d : ℕ} [NeZero M] (a a' : ZMod M) (t : ℕ) (h : d ∣ M * t) :
    (((a + a').val * t : ℕ) : ZMod d) = ((a.val * t : ℕ) : ZMod d) + ((a'.val * t : ℕ) : ZMod d) := by
  rw [ZMod.val_add, cast_mod_mul _ _ h]
  push_cast
  ring

theorem left_distrib (h : r.checkOrders = true) (x y z : r.Carrier) :
    r.mul x (y + z) = r.mul x y + r.mul x z := by
  funext l
  simp only [mul, add_apply', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ u : ZMod (r.m j), (x i).val * u.val * r.c i j l = u.val * ((x i).val * r.c i j l) :=
    fun u => by ring
  rw [e, e, e]
  exact cast_val_add _ _ _ (dvd_mul_mid _ (checkOrders_spec h i j l).2)

theorem right_distrib (h : r.checkOrders = true) (x y z : r.Carrier) :
    r.mul (x + y) z = r.mul x z + r.mul y z := by
  funext l
  simp only [mul, add_apply', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ u : ZMod (r.m i), u.val * (z j).val * r.c i j l = u.val * ((z j).val * r.c i j l) :=
    fun u => by ring
  rw [e, e, e]
  exact cast_val_add _ _ _ (dvd_mul_mid _ (checkOrders_spec h i j l).1)

theorem zero_mul' (x : r.Carrier) : r.mul 0 x = 0 := by
  funext l
  have h0 : ∀ i, (0 : r.Carrier) i = 0 := fun _ => rfl
  simp only [mul, h0, ZMod.val_zero, Nat.zero_mul, Nat.cast_zero, Finset.sum_const_zero]

theorem mul_zero' (x : r.Carrier) : r.mul x 0 = 0 := by
  funext l
  have h0 : ∀ i, (0 : r.Carrier) i = 0 := fun _ => rfl
  simp only [mul, h0, ZMod.val_zero, Nat.mul_zero, Nat.zero_mul, Nat.cast_zero,
    Finset.sum_const_zero]

/-- A coordinate of a product read as a number, times `c`, modulo `d`, for `d` dividing `m_a c`. -/
theorem val_mul_apply_mul (x y : r.Carrier) (a : Fin r.k) {d : ℕ} (c : ℕ) (hd : d ∣ r.m a * c) :
    (((r.mul x y a).val * c : ℕ) : ZMod d) =
      (((∑ i : Fin r.k, ∑ j : Fin r.k, (x i).val * (y j).val * r.c i j a) * c : ℕ) : ZMod d) := by
  rw [mul_apply, ZMod.val_natCast]
  exact cast_mod_mul _ _ hd

theorem mul_assoc' (h : r.checkOrders = true) (ha : r.checkAssociative = true) (x y z : r.Carrier) :
    r.mul (r.mul x y) z = r.mul x (r.mul y z) := by
  funext l
  have hL : ∀ a b : Fin r.k, (((r.mul x y a).val * (z b).val * r.c a b l : ℕ) : ZMod (r.m l)) =
      ∑ i : Fin r.k, ∑ j : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) : ZMod (r.m l)) := by
    intro a b
    rw [Nat.mul_assoc, val_mul_apply_mul x y a _ (dvd_mul_mid _ (checkOrders_spec h a b l).1),
      Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hR : ∀ i a : Fin r.k, (((x i).val * (r.mul y z a).val * r.c i a l : ℕ) : ZMod (r.m l)) =
      ∑ j : Fin r.k, ∑ b : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c j b a * r.c i a l) : ℕ) : ZMod (r.m l)) := by
    intro i a
    rw [show (x i).val * (r.mul y z a).val * r.c i a l =
        (r.mul y z a).val * ((x i).val * r.c i a l) by ring,
      val_mul_apply_mul y z a _ (dvd_mul_mid _ (checkOrders_spec h i a l).2),
      Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ring
  have hchk : ∀ i j b : Fin r.k,
      ∑ a : Fin r.k, (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) :
        ZMod (r.m l)) =
      ∑ a : Fin r.k, (((x i).val * (y j).val * (z b).val * (r.c j b a * r.c i a l) : ℕ) :
        ZMod (r.m l)) := by
    intro i j b
    simp only [Nat.cast_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have hc := checkAssociative_spec ha i j b l
    push_cast at hc
    exact hc
  show ∑ a : Fin r.k, ∑ b : Fin r.k, (((r.mul x y a).val * (z b).val * r.c a b l : ℕ) : ZMod (r.m l)) =
    ∑ i : Fin r.k, ∑ a : Fin r.k, (((x i).val * (r.mul y z a).val * r.c i a l : ℕ) : ZMod (r.m l))
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hL a b,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => hR i a]
  calc ∑ a : Fin r.k, ∑ b : Fin r.k, ∑ i : Fin r.k, ∑ j : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) : ZMod (r.m l))
      = ∑ a : Fin r.k, ∑ i : Fin r.k, ∑ b : Fin r.k, ∑ j : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin r.k, ∑ i : Fin r.k, ∑ j : Fin r.k, ∑ b : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin r.k, ∑ a : Fin r.k, ∑ j : Fin r.k, ∑ b : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_comm
    _ = ∑ i : Fin r.k, ∑ j : Fin r.k, ∑ a : Fin r.k, ∑ b : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin r.k, ∑ j : Fin r.k, ∑ b : Fin r.k, ∑ a : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c i j a * r.c a b l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin r.k, ∑ j : Fin r.k, ∑ b : Fin r.k, ∑ a : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c j b a * r.c i a l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun b _ => hchk i j b
    _ = ∑ i : Fin r.k, ∑ j : Fin r.k, ∑ a : Fin r.k, ∑ b : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c j b a * r.c i a l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin r.k, ∑ a : Fin r.k, ∑ j : Fin r.k, ∑ b : Fin r.k,
        (((x i).val * (y j).val * (z b).val * (r.c j b a * r.c i a l) : ℕ) : ZMod (r.m l)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The ring of a row that passes `check`: the additive group `ℤ/m₀ × ⋯ × ℤ/m_{k-1}` with the
product `RingRow.mul`. -/
@[instance_reducible] def nonUnitalRing (h : r.check = true) : NonUnitalRing r.Carrier :=
  have h' : r.checkOrders = true ∧ r.checkAssociative = true := by
    simp only [check, Bool.and_eq_true_iff] at h
    exact ⟨h.1.2, h.2⟩
  { (inferInstance : AddCommGroup r.Carrier) with
    mul := r.mul
    left_distrib := left_distrib h'.1
    right_distrib := right_distrib h'.1
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    mul_assoc := mul_assoc' h'.1 h'.2 }

/-- The order of the ring of a row is the product of the orders of the factors. -/
theorem card_carrier : Fintype.card r.Carrier = ∏ i : Fin r.k, r.m i := by
  rw [show Fintype.card r.Carrier = Fintype.card ((i : Fin r.k) → ZMod (r.m i)) from rfl,
    Fintype.card_pi]
  simp only [ZMod.card]

end RingRow

/-! ### An isomorphism invariant -/

namespace RingRow

/-- The coordinates of the element with number `a`: the digits of `a` in the mixed radix of the
factor orders, the first one least significant. -/
def coordsOf : List ℕ → ℕ → List ℕ
  | [], _ => []
  | m :: ms, a => a % m :: coordsOf ms (a / m)

/-- The number of the element with the coordinates `v`, inverse to `coordsOf`. -/
def indexOf : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | m :: ms, [] => m * indexOf ms []
  | m :: ms, x :: xs => x % m + m * indexOf ms xs

/-- The least `s < n` with `p s`, or `n` if there is none. -/
def firstBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if firstBelow p k < k then firstBelow p k else if p k then k else k + 1

/-- The Mersenne prime `2⁶¹ - 1`, the modulus of the invariant. -/
def modulus : ℕ := 2 ^ 61 - 1

variable (r : RingRow)

/-- The order of the ring, the product of the factor orders. -/
def size : ℕ := r.mods.foldl (fun a m => a * m) 1

/-- The number of the product of the elements with numbers `a` and `b`. -/
def prodIdx (a b : ℕ) : ℕ :=
  let xa := coordsOf r.mods a
  let xb := coordsOf r.mods b
  indexOf r.mods ((List.range r.k).map fun l =>
    sumBelow (fun i => sumBelow (fun j => xa.getD i 0 * xb.getD j 0 * r.c i j l) r.k) r.k)

/-- The multiplication table of the elements, one byte per entry as in `bytesTable`. -/
def tableW : ℕ :=
  sumBelow (fun t => r.prodIdx (t / r.size) (t % r.size) <<< (8 * t)) (r.size * r.size)

/-- The number of `s` times the element with number `a`. -/
def scal (s a : ℕ) : ℕ := indexOf r.mods ((coordsOf r.mods a).map fun x => s * x)

/-- The additive order of the element with number `a`. -/
def addOrder (a : ℕ) : ℕ :=
  ((coordsOf r.mods a).zip r.mods).foldl (fun o p => Nat.lcm o (p.2 / Nat.gcd p.1 p.2)) 1

/-- The multiples `s a` for `s < max n 4` and the elements `a`, one byte per entry, `s a` at the
position `s n + a`. -/
def scalTable : ℕ :=
  sumBelow (fun t => r.scal (t / r.size) (t % r.size) <<< (8 * t)) (max r.size 4 * r.size)

/-- The additive orders of the elements, one byte each. -/
def orderTable : ℕ := sumBelow (fun a => r.addOrder a <<< (8 * a)) r.size

/-- An invariant of the ring of a row, from the multiplication table `M`, the multiples `s x`, and the
additive orders `o`, each computed once as a table: the order plus `32` times, modulo `modulus`, the sum
over the elements `x` of the squares of their colours, the base-64 digits of `o(x)`, `o(xx)`, the least
`s` with `s x = xx` and with `s x = x(xx)`, the numbers of `y` with `yx = 0`, with `xy = yx`, with
`xy = 2x`, with `xy = 2y`, with `xy = 3x`, and with `xy = 3y`, and the sum over `y` of `64 ^ o(yx)`, plus
the base-1024 digits of the factor orders and of the numbers of pairs `(x, y)` with `xx = 2 (yy)` and
with `xx = 3 (yy)`. These are defined by the ring operations and the additive group, so they do not
change under an isomorphism; the factor orders are those of the canonical decomposition of the additive
group. -/
def invariant : ℕ :=
  let n := r.size
  let W := r.tableW
  let S := r.scalTable
  let O := r.orderTable
  let M := entry n W
  let sc := entry n S
  let ord := fun a => (O >>> (8 * a)) % 256
  let mult := fun x v => firstBelow (fun s => sc s x == v) n
  let colour := fun x =>
    [ord x, ord (M x x), mult x (M x x), mult x (M x (M x x)),
     countBelow (fun y => M y x == 0) n, countBelow (fun y => M x y == M y x) n,
     countBelow (fun y => M x y == sc 2 x) n, countBelow (fun y => M x y == sc 2 y) n,
     countBelow (fun y => M x y == sc 3 x) n, countBelow (fun y => M x y == sc 3 y) n,
     sumBelow (fun y => 64 ^ ord (M y x)) n].foldl (fun c v => c * 64 + v) 0 % modulus
  let total := sumBelow (fun x => colour x * colour x % modulus) n
  let g := fun s => sumBelow (fun x => countBelow (fun y => M x x == sc s (M y y)) n) n
  let h := (r.mods ++ [g 2, g 3]).foldl (fun c v => c * 1024 + v) 0
  n + 32 * ((total + h) % modulus)

end RingRow

end Catalogue.Census
