import Catalogue.Support.SplitSimpleLie

/-! The split simple Lie algebras and their maps: O000202 (Split simple Lie algebras), M000452
(Bracket of a split simple Lie algebra), and M000702 (Split simple Lie algebra Killing form).

Let `Φ` be an irreducible reduced root system of rank `l`, given by its Cartan type
(`SplitSimpleLieAlgebras.CartanType`), with the simple roots `α_1, …, α_l` numbered as in the
plates of Bourbaki. An element of the root lattice is written as the list of its coordinates in the
simple roots, so that `α_{i+1}` is the unit vector with `1` at position `i` (positions count from
`0`, as do the indices of the simple roots in `cartanMatrix` and `squaredLength`). The algebra
`𝔤_Φ(F)` is given by its structure constants in the Chevalley basis that the record fixes:

* `cartanMatrix` holds Bourbaki's Cartan integers `⟨α_i, α_j^∨⟩` and `squaredLength` the squared
  lengths `(α_i, α_i)`, normalised to `2` for the short roots, which give the inner product
  `(α_i, α_j) = ⟨α_i, α_j^∨⟩ (α_j, α_j) / 2` (`rootInner`).
* `rootLayers` finds the positive roots height by height from root strings, and `positiveRoots`
  lists them by height and then in decreasing lexicographic order of their coordinates
  (`precedes`), so that `α_1, …, α_l` come first.
* The basis is `h_1, …, h_l` (indices `0, …, l - 1`), then `e_β` for the positive roots `β` in this
  order, then `e_{-β}` for the positive roots in the same order, so that the dimension `dim Φ` is
  `l + |Φ|` with `|Φ| = 2 |Φ^+|`.
* `structureN` computes the constants `N_{β,γ}` by Carter's algorithm: `N_{β,γ} = r + 1` on the
  extraspecial pairs (`extraspecialPair`), where `r` is the largest integer with `γ - rβ` a root,
  and every other value follows from Carter's relations (`specialN`, `reduceN`).
* `bracketBasis Φ a b` is the bracket `[b_a, b_b]` of two basis elements as a formal integer
  combination, following the record: `[h_i, h_j] = 0`, `[h_i, e_β] = ⟨β, α_i^∨⟩ e_β`,
  `[e_β, e_{-β}] = h_β` with `h_β` the combination of the `h_j` with the coordinates of the
  coroot `β^∨ = 2β/(β, β)` in the simple coroots (`corootCoeff`), `[e_β, e_γ] = N_{β,γ} e_{β+γ}`
  when `β + γ` is a root, and `0` otherwise. `structureConstant` holds its coefficients and
  `SplitSimpleLieAlgebras.tensor` their images in a commutative ring.

The record orders the positive roots "by height and then lexicographically by their coordinates in
the simple roots"; this is read as decreasing lexicographic order, the regular ordering of the
literature in which the simple roots come first in Bourbaki's numbering. Everything is computable,
and small cases reduce in the kernel. The record's field of characteristic zero is kept as a
parameter of the algebra and its maps; the structure constants are integers, and
`SplitSimpleLieAlgebras.tensor` is defined over every commutative ring.

The bracket is alternating and satisfies the Jacobi identity, checked by computation in Lean
(`SplitSimpleLie.lieCheck`) for the types `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`, and `G_2`,
which get their `LieRing` and `LieAlgebra` instances here. For the other types these instances are
missing, since the computation grows quickly (for `D_4` it ran out of the memory allowed for a
build); the Jacobi identity is checked outside Lean for every type up to `E_8`. The Killing
form, with values vectors with one coordinate, is the trace of the composite of the left
multiplications, which is Mathlib's `killingForm` when the instances exist
(`splitSimpleLieKillingForm_eq_killingForm`). -/

namespace Catalogue

open OpenTanuki Module

namespace SplitSimpleLieAlgebras

/-- The Cartan type of an irreducible reduced root system, with the record's conditions on the rank:
`A_l` (`l ≥ 1`), `B_l` (`l ≥ 2`), `C_l` (`l ≥ 3`), `D_l` (`l ≥ 4`), `E_6`, `E_7`, `E_8`, `F_4`,
or `G_2`. For a numeral rank the condition is proved by `decide`, so that `A 2` is the type
`A_2`. -/
inductive CartanType where
  /-- The type `A_l`, `l ≥ 1`. -/
  | A (l : ℕ) (hl : 1 ≤ l := by try decide)
  /-- The type `B_l`, `l ≥ 2`. -/
  | B (l : ℕ) (hl : 2 ≤ l := by try decide)
  /-- The type `C_l`, `l ≥ 3`. -/
  | C (l : ℕ) (hl : 3 ≤ l := by try decide)
  /-- The type `D_l`, `l ≥ 4`. -/
  | D (l : ℕ) (hl : 4 ≤ l := by try decide)
  /-- The type `E_6`. -/
  | E6
  /-- The type `E_7`. -/
  | E7
  /-- The type `E_8`. -/
  | E8
  /-- The type `F_4`. -/
  | F4
  /-- The type `G_2`. -/
  | G2

/-- The rank `l` of a Cartan type, the number of its simple roots. -/
def CartanType.rank : CartanType → ℕ
  | .A l _ => l
  | .B l _ => l
  | .C l _ => l
  | .D l _ => l
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .G2 => 2

/-- The Cartan matrix of the Cartan type `t`, with the simple roots numbered as in the plates of
Bourbaki: the entry at `(i, j)`, for `i, j < l` counted from `0`, is the Cartan integer
`⟨α_{i+1}, α_{j+1}^∨⟩ = 2 (α_{i+1}, α_{j+1}) / (α_{j+1}, α_{j+1})`. The Dynkin diagram is the chain
`α_1 - α_2 - ⋯ - α_l` for `A_l`, `B_l`, `C_l`, with the double bond `α_{l-1} = α_l` and `α_l` short
in `B_l` and long in `C_l`; for `D_l` it is the chain up to `α_{l-1}` with `α_l` joined to
`α_{l-2}`; for `E_6`, `E_7`, `E_8` it is the chain `α_1 - α_3 - α_4 - ⋯ - α_l` with `α_2` joined to
`α_4`; for `F_4` it is `α_1 - α_2 = α_3 - α_4` with `α_1, α_2` long; and for `G_2` the triple bond
`α_1 ≡ α_2` with `α_1` short. -/
def cartanMatrix (t : CartanType) (i j : ℕ) : ℤ :=
  if i = j then 2 else
  let chain := i + 1 = j ∨ j + 1 = i
  match t with
  | .A _ _ => if chain then -1 else 0
  | .B l _ => if i + 2 = l ∧ j + 1 = l then -2 else if chain then -1 else 0
  | .C l _ => if i + 1 = l ∧ j + 2 = l then -2 else if chain then -1 else 0
  | .D l _ =>
    if (chain ∧ i + 1 < l ∧ j + 1 < l) ∨ (i + 3 = l ∧ j + 1 = l) ∨ (i + 1 = l ∧ j + 3 = l) then -1
    else 0
  | .E6 | .E7 | .E8 =>
    if [(0, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (1, 3)].contains (min i j, max i j) then -1
    else 0
  | .F4 => if i = 1 ∧ j = 2 then -2 else if chain then -1 else 0
  | .G2 => if i = 1 ∧ j = 0 then -3 else if chain then -1 else 0

/-- The squared length `(α_{i+1}, α_{i+1})` of the simple root `α_{i+1}` (counted from `0`),
normalised so that the short roots have squared length `2`: the long roots have squared length `4`
in `B_l`, `C_l`, `F_4` and `6` in `G_2`, and all roots have squared length `2` in `A_l`, `D_l`, and
`E_l`. -/
def squaredLength (t : CartanType) (i : ℕ) : ℤ :=
  match t with
  | .B l _ => if i + 1 < l then 4 else 2
  | .C l _ => if i + 1 < l then 2 else 4
  | .F4 => if i < 2 then 4 else 2
  | .G2 => if i = 0 then 2 else 6
  | _ => 2

/-- The coordinatewise sum `β + γ` of two elements of the root lattice. -/
def rootAdd (β γ : List ℤ) : List ℤ := List.zipWith (· + ·) β γ

/-- The coordinatewise difference `β - γ` of two elements of the root lattice. -/
def rootSub (β γ : List ℤ) : List ℤ := List.zipWith (· - ·) β γ

/-- The negative `-β` of an element of the root lattice. -/
def rootNeg (β : List ℤ) : List ℤ := β.map (- ·)

/-- The multiple `k β` of an element of the root lattice. -/
def rootSMul (k : ℤ) (β : List ℤ) : List ℤ := β.map (k * ·)

/-- The height `β_1 + ⋯ + β_l` of an element `β = ∑ i, β_i α_i` of the root lattice. -/
def rootHeight (β : List ℤ) : ℤ := β.sum

/-- The simple root `α_{i+1}` of a root system of rank `l`: the unit vector with `1` at position
`i`. -/
def simpleRoot (l i : ℕ) : List ℤ := (List.range l).map fun j => if j = i then 1 else 0

/-- The Cartan integer `⟨β, α_{i+1}^∨⟩ = ∑ j, β_j ⟨α_j, α_{i+1}^∨⟩` of an element `β` of the root
lattice. -/
def cartanInteger (t : CartanType) (β : List ℤ) (i : ℕ) : ℤ :=
  ((List.range t.rank).map fun j => β.getD j 0 * cartanMatrix t j i).sum

/-- The inner product `(β, γ) = ∑ i j, β_i γ_j (α_i, α_j)` of two elements of the root lattice,
where `(α_i, α_j) = ⟨α_i, α_j^∨⟩ (α_j, α_j) / 2`. -/
def rootInner (t : CartanType) (β γ : List ℤ) : ℤ :=
  ((List.range t.rank).map fun i => ((List.range t.rank).map fun j =>
    β.getD i 0 * γ.getD j 0 * (cartanMatrix t i j * squaredLength t j / 2)).sum).sum

/-- `β` comes after `γ` in lexicographic order of the coordinates: at the first position where they
differ, the coordinate of `β` is larger. -/
def lexGT : List ℤ → List ℤ → Bool
  | a :: as, b :: bs => if a = b then lexGT as bs else decide (b < a)
  | _, _ => false

/-- The order of the record on the positive roots: `β` comes before `γ` when its height is smaller,
or when the heights are equal and `β` is larger in lexicographic order of the coordinates, so that
roots of equal height are listed in decreasing lexicographic order. -/
def precedes (β γ : List ℤ) : Bool :=
  rootHeight β < rootHeight γ || (rootHeight β == rootHeight γ && lexGT β γ)

/-- Inserts `γ` into a list of roots of equal height kept in the order `precedes`, unless it is
already there. -/
def insertRoot (γ : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => [γ]
  | δ :: rest =>
    if γ = δ then δ :: rest else if lexGT γ δ then γ :: δ :: rest else δ :: insertRoot γ rest

/-- The length `p` of the part `β - p α, …, β - α` of the `α`-string through the positive root `β`
below `β`, for a simple root `α`, where `layers` lists the positive roots of heights
`h, h - 1, …, 1` (the roots of height `h` first) and `β` has height `h`: the largest `p ≤ 3` such
that `β - k α` is among the roots of height `h - k` for `1 ≤ k ≤ p`. Root strings have at most four
elements, so `p ≤ 3`. -/
def stringDepth (layers : List (List (List ℤ))) (β α : List ℤ) : ℕ :=
  match layers with
  | _ :: l₁ :: rest =>
    if l₁.contains (rootSub β α) then
      match rest with
      | l₂ :: rest' =>
        if l₂.contains (rootSub β (rootSMul 2 α)) then
          match rest' with
          | l₃ :: _ => if l₃.contains (rootSub β (rootSMul 3 α)) then 3 else 2
          | [] => 2
        else 1
      | [] => 1
    else 0
  | _ => 0

/-- The positive roots of the next height, from the list `layers` of the positive roots of heights
`h, h - 1, …, 1` (the roots of height `h` first): the sums `β + α_{i+1}` of a root `β` of height `h`
and a simple root such that the `α_{i+1}`-string through `β`, which runs from `β - p α_{i+1}` to
`β + q α_{i+1}` with `p - q = ⟨β, α_{i+1}^∨⟩`, goes beyond `β`, that is `q > 0`. Each root is listed
once, in the order `precedes`. -/
def nextHeight (t : CartanType) (layers : List (List (List ℤ))) : List (List ℤ) :=
  (layers.headD []).foldl (fun acc β => (List.range t.rank).foldl (fun acc i =>
    if (stringDepth layers β (simpleRoot t.rank i) : ℤ) - cartanInteger t β i > 0 then
      insertRoot (rootAdd β (simpleRoot t.rank i)) acc
    else acc) acc) []

/-- Adds the positive roots of the following heights to `layers` (the roots of the greatest height
first), at most `fuel` times, and stops when a height has no roots. -/
def layersAux (t : CartanType) : ℕ → List (List (List ℤ)) → List (List (List ℤ))
  | 0, layers => layers
  | fuel + 1, layers =>
    match nextHeight t layers with
    | [] => layers
    | next => layersAux t fuel (next :: layers)

/-- The positive roots of the Cartan type `t` grouped by height: the list at position `h` holds the
roots of height `h + 1` in the order `precedes`. They are found height by height from the simple
roots by `nextHeight`; the heights of the roots are below the Coxeter number, at most `2l + 28`, so
the `2l + 30` steps allowed suffice. -/
def rootLayers (t : CartanType) : List (List (List ℤ)) :=
  (layersAux t (2 * t.rank + 30) [(List.range t.rank).map (simpleRoot t.rank)]).reverse

/-- The positive roots of the Cartan type `t` in the order of the record: by height, and then in
decreasing lexicographic order of their coordinates in the simple roots, so that `α_1, …, α_l` come
first. -/
def positiveRoots (t : CartanType) : List (List ℤ) :=
  (rootLayers t).flatten

/-- The dimension `l + |Φ| = l + 2 |Φ^+|` of the split simple Lie algebra of type `t`. -/
def dim (t : CartanType) : ℕ :=
  t.rank + 2 * (positiveRoots t).length

/-- `β` is a positive root: its height `h` is positive and it is among the roots of height `h`. -/
def isPositiveRoot (t : CartanType) (β : List ℤ) : Bool :=
  0 < rootHeight β && ((rootLayers t).getD ((rootHeight β).toNat - 1) []).contains β

/-- `β` is a root, positive or negative. -/
def isRoot (t : CartanType) (β : List ℤ) : Bool :=
  isPositiveRoot t β || isPositiveRoot t (rootNeg β)

/-- The largest `r ≤ 3` such that `γ - β, …, γ - r β` are roots, which is the largest integer `r`
with `γ - r β` a root for roots `β ≠ ±γ`, since root strings are unbroken and have at most four
elements. -/
def stringBelow (t : CartanType) (β γ : List ℤ) : ℕ :=
  if isRoot t (rootSub γ β) then
    if isRoot t (rootSub γ (rootSMul 2 β)) then
      if isRoot t (rootSub γ (rootSMul 3 β)) then 3 else 2
    else 1
  else 0

/-- The extraspecial pair `(r₁, s₁)` with sum the positive root `g`: among the special pairs
`(r, s)` of positive roots with `r + s = g` and `r` before `s` in the order `precedes`, the one
whose `r` comes first. -/
def extraspecialPair (t : CartanType) (g : List ℤ) : List ℤ × List ℤ :=
  match (positiveRoots t).find? fun r => isPositiveRoot t (rootSub g r) && precedes r (rootSub g r)
  with
  | some r => (r, rootSub g r)
  | none => (g, g)

/-- `N_{β,γ}` for two roots of the same sign with `β + γ` a root, from the values `special r s` on
the special pairs by Carter's relations `N_{γ,β} = -N_{β,γ}` and `N_{-β,-γ} = -N_{β,γ}`. -/
def sameSignN (special : List ℤ → List ℤ → ℤ) (β γ : List ℤ) : ℤ :=
  if 0 < rootHeight β then (if precedes β γ then special β γ else -special γ β)
  else
    -(if precedes (rootNeg β) (rootNeg γ) then special (rootNeg β) (rootNeg γ)
      else -special (rootNeg γ) (rootNeg β))

/-- `N_{β,γ}` for two roots `β, γ`, from the values `special r s` on the special pairs: `0` unless
`β + γ` is a root, the value of `sameSignN` when `β` and `γ` have the same sign, and otherwise, with
`δ := -(β + γ)`, Carter's relation `N_{β,γ}/(δ, δ) = N_{γ,δ}/(β, β) = N_{δ,β}/(γ, γ)` applied to the
pair among `(γ, δ)` and `(δ, β)` whose roots have the same sign. -/
def reduceN (t : CartanType) (special : List ℤ → List ℤ → ℤ) (β γ : List ℤ) : ℤ :=
  let δ := rootNeg (rootAdd β γ)
  if !isRoot t (rootAdd β γ) then 0
  else if (0 < rootHeight β) == (0 < rootHeight γ) then sameSignN special β γ
  else if (0 < rootHeight δ) == (0 < rootHeight γ) then
    sameSignN special γ δ * rootInner t δ δ / rootInner t β β
  else sameSignN special δ β * rootInner t δ δ / rootInner t γ γ

/-- `N_{r,s}` for a special pair `(r, s)` with sum `g`, given the values `N` on pairs whose sum has
smaller height. For the extraspecial pair `(r₁, s₁)` it is `r + 1`, where `r` is the largest integer
with `s - r r₁` a root, as the record's signs require. For every other special pair it follows from
Carter's relation for the four roots `r, s, u := -r₁, v := -s₁`, whose sum is `0`:
`N_{r,s} N_{u,v}/(g, g) + N_{s,u} N_{r,v}/(s + u, s + u) + N_{u,r} N_{s,v}/(u + r, u + r) = 0`. -/
def specialN (t : CartanType) (N : List ℤ → List ℤ → ℤ) (r s : List ℤ) : ℤ :=
  let g := rootAdd r s
  let (r₁, s₁) := extraspecialPair t g
  if r = r₁ then (stringBelow t r s : ℤ) + 1
  else
    let u := rootNeg r₁
    let v := rootNeg s₁
    let q₁ := rootInner t (rootAdd s u) (rootAdd s u)
    let q₂ := rootInner t (rootAdd u r) (rootAdd u r)
    let num := -(rootInner t g g * (N s u * N r v * q₂ + N u r * N s v * q₁))
    num / (q₁ * q₂ * N u v)

/-- Carter's algorithm for the structure constants `N_{β,γ}` with recursion depth `fuel`: each level
computes the values on special pairs from those of the next level, whose sums have smaller height,
so a depth above the largest height gives the constants. -/
def structureN (t : CartanType) : ℕ → List ℤ → List ℤ → ℤ
  | 0 => fun _ _ => 0
  | k + 1 => reduceN t (specialN t (structureN t k))

/-- The structure constant `N_{β,γ}` of the record for roots `β, γ`, with
`[e_β, e_γ] = N_{β,γ} e_{β+γ}` when `β + γ` is a root and `N_{β,γ} = 0` when it is not. The
recursion depth `2l + 30` exceeds the heights of the roots. -/
def structureConstantN (t : CartanType) (β γ : List ℤ) : ℤ :=
  structureN t (2 * t.rank + 30) β γ

/-- The root `β` of the basis element `e_β` with index `a` (from `0`): none for `a < l`, the indices
of `h_1, …, h_l`, the positive root at position `a - l` for `l ≤ a < l + n`, and the negative of the
positive root at position `a - l - n` for `l + n ≤ a`, where `n` is the number of positive roots. -/
def rootOfIndex (t : CartanType) (a : ℕ) : Option (List ℤ) :=
  let n := (positiveRoots t).length
  if a < t.rank then none
  else if a < t.rank + n then (positiveRoots t)[a - t.rank]?
  else ((positiveRoots t)[a - t.rank - n]?).map rootNeg

/-- The index of the basis element `e_γ` for a root `γ`. -/
def indexOfRoot (t : CartanType) (γ : List ℤ) : ℕ :=
  if 0 < rootHeight γ then t.rank + (positiveRoots t).idxOf γ
  else t.rank + (positiveRoots t).length + (positiveRoots t).idxOf (rootNeg γ)

/-- The coefficient of `h_{j+1}` in `h_β`, the coordinate of the coroot
`β^∨ = 2β/(β, β) = ∑ j, β_j (α_j, α_j)/(β, β) α_j^∨` at the simple coroot `α_{j+1}^∨`. -/
def corootCoeff (t : CartanType) (β : List ℤ) (j : ℕ) : ℤ :=
  β.getD j 0 * squaredLength t j / rootInner t β β

/-- The bracket `[b_a, b_b]` of the basis elements with indices `a` and `b` (from `0`), as the list
of pairs `(index, coefficient)` with nonzero coefficient: `[h_i, h_j] = 0`,
`[h_i, e_γ] = ⟨γ, α_i^∨⟩ e_γ`, `[e_β, h_j] = -⟨β, α_j^∨⟩ e_β`, `[e_β, e_{-β}] = h_β`,
`[e_β, e_γ] = N_{β,γ} e_{β+γ}` when `β + γ` is a root, and `0` otherwise. -/
def bracketBasis (t : CartanType) (a b : ℕ) : List (ℕ × ℤ) :=
  List.filter (fun p => p.2 ≠ 0) <|
  match rootOfIndex t a, rootOfIndex t b with
  | none, none => []
  | none, some γ => [(b, cartanInteger t γ a)]
  | some β, none => [(a, -cartanInteger t β b)]
  | some β, some γ =>
    if rootAdd β γ = rootSMul 0 β then (List.range t.rank).map fun j => (j, corootCoeff t β j)
    else if isRoot t (rootAdd β γ) then [(indexOfRoot t (rootAdd β γ), structureConstantN t β γ)]
    else []

/-- The structure constants of the split simple Lie algebra of type `t` in its Chevalley basis:
`[b_a, b_b] = ∑ c, structureConstant t a b c b_c`. -/
def structureConstant (t : CartanType) (a b c : ℕ) : ℤ :=
  SplitSimpleLie.coeff (bracketBasis t a b) c

/-- The structure constants of the split simple Lie algebra of type `t` in a commutative ring `R`:
the images of the integers `structureConstant t a b c`, in the Chevalley basis
`h_1, …, h_l, e_β (β > 0), e_{-β} (β > 0)` ordered as in the record. -/
def tensor (t : CartanType) (R : Type*) [CommRing R] : Tensor (dim t) (dim t) (dim t) R :=
  fun a b c => (structureConstant t a b c : R)

end SplitSimpleLieAlgebras

open SplitSimpleLieAlgebras

/-- The split simple Lie algebra `𝔤_Φ(F)` of the Cartan type `Φ` over a field `F` of characteristic
zero: the algebra with the Chevalley basis `h_1, …, h_l`, `e_β` for the positive roots `β`, and
`e_{-β}` for the positive roots, in the order of the record, and with the bracket
`[b_a, b_b] := ∑ c, structureConstant Φ a b c b_c` as product. -/
abbrev SplitSimpleLieAlgebras (Φ : CartanType) (F : Type*) [Field F] [CharZero F] : Type _ :=
  StructAlg F (SplitSimpleLieAlgebras.tensor Φ F)

/-- The Chevalley basis `h_1, …, h_l, e_β (β > 0), e_{-β} (β > 0)` of `𝔤_Φ(F)`, with the positive
roots ordered by height and then in decreasing lexicographic order of their coordinates. -/
noncomputable def SplitSimpleLieAlgebras.basis (Φ : CartanType) (F : Type*) [Field F] [CharZero F] :
    Basis (Fin (dim Φ)) F (SplitSimpleLieAlgebras Φ F) :=
  StructAlg.basis

/-- The bracket of `𝔤_Φ(F)`, the bilinear map `(x, y) ↦ [x, y]`, the product of the algebra. -/
noncomputable def splitSimpleLieBracket (Φ : CartanType) (F : Type*) [Field F] [CharZero F] :
    SplitSimpleLieAlgebras Φ F →ₗ[F] SplitSimpleLieAlgebras Φ F →ₗ[F] SplitSimpleLieAlgebras Φ F :=
  LinearMap.mul F (SplitSimpleLieAlgebras Φ F)

/-- The Killing form `κ(x, y) := tr(ad_x ad_y)` of `𝔤_Φ(F)`, where `ad_x` is the linear map
`y ↦ [x, y]`, as a bilinear map to vectors with one coordinate. -/
noncomputable def splitSimpleLieKillingForm (Φ : CartanType) (F : Type*) [Field F] [CharZero F] :
    SplitSimpleLieAlgebras Φ F →ₗ[F] SplitSimpleLieAlgebras Φ F →ₗ[F] (Fin 1 → F) :=
  ((LinearMap.mul F (Module.End F (SplitSimpleLieAlgebras Φ F))).compl₁₂
      (LinearMap.mul F (SplitSimpleLieAlgebras Φ F))
      (LinearMap.mul F (SplitSimpleLieAlgebras Φ F))).compr₂
    ((LinearMap.pi fun _ => LinearMap.id).comp (LinearMap.trace F (SplitSimpleLieAlgebras Φ F)))

namespace SplitSimpleLieAlgebras

/-- The structure constants are the images of the integer constants `tensor t ℤ`. -/
theorem tensor_apply (t : CartanType) (R : Type*) [CommRing R] (a b c : Fin (dim t)) :
    tensor t R a b c = (structureConstant t a b c : R) :=
  rfl

/-- The bracket of a basis element with an element `z`: `[b_a, z]_k = ∑ j, N(a, j, k) z_j`, with
`N := structureConstant Φ`. -/
theorem basis_mul_apply {Φ : CartanType} {F : Type*} [Field F] [CharZero F] (a : Fin (dim Φ))
    (z : SplitSimpleLieAlgebras Φ F) (k : Fin (dim Φ)) :
    (basis Φ F a * z) k = ∑ j : Fin (dim Φ), (structureConstant Φ a j k : F) * z j := by
  rw [StructAlg.mul_apply, Finset.sum_eq_single a (fun i _ hi => by
    simp only [basis, StructAlg.basis_apply, Ne.symm hi, ↓reduceIte, mul_zero, zero_mul,
      Finset.sum_const_zero]) (by simp)]
  simp only [basis, StructAlg.basis_apply, ↓reduceIte, mul_one, tensor_apply]

/-- The bracket of two basis elements: `[b_a, b_b] = ∑ c, N(a, b, c) b_c`, with
`N := structureConstant Φ`. -/
theorem basis_mul_basis {Φ : CartanType} {F : Type*} [Field F] [CharZero F] (a b : Fin (dim Φ)) :
    basis Φ F a * basis Φ F b =
      ∑ c : Fin (dim Φ), (structureConstant Φ a b c : F) • basis Φ F c := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.sum_apply, Finset.sum_eq_single k (fun c _ hc => by
    simp only [StructAlg.smul_apply, basis, StructAlg.basis_apply, hc, ↓reduceIte, mul_zero])
    (by simp)]
  simp only [StructAlg.smul_apply, basis, StructAlg.basis_apply, ↓reduceIte, mul_one]
  exact StructAlg.basis_mul_basis_apply a b k

/-- The Killing form at `x` and `y` is the trace of `z ↦ [x, [y, z]]`, computed in the Chevalley
basis: `κ(x, y) = ∑ c, [x, [y, b_c]]_c`. -/
theorem splitSimpleLieKillingForm_apply {Φ : CartanType} {F : Type*} [Field F] [CharZero F]
    (x y : SplitSimpleLieAlgebras Φ F) :
    splitSimpleLieKillingForm Φ F x y 0 =
      ∑ c, (x * (y * (StructAlg.equivFun.symm (Pi.single c 1) : SplitSimpleLieAlgebras Φ F))) c :=
  StructAlg.trace_mul_mul x y

/-- The Killing form at two basis elements: `κ(b_a, b_b) = ∑ c m, N(a, m, c) N(b, c, m)`, with
`N := structureConstant Φ`. -/
theorem splitSimpleLieKillingForm_basis {Φ : CartanType} {F : Type*} [Field F] [CharZero F]
    (a b : Fin (dim Φ)) :
    splitSimpleLieKillingForm Φ F (basis Φ F a) (basis Φ F b) 0 =
      ∑ c : Fin (dim Φ), ∑ m : Fin (dim Φ),
        (structureConstant Φ a m c : F) * (structureConstant Φ b c m : F) := by
  rw [splitSimpleLieKillingForm_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : (StructAlg.equivFun.symm (Pi.single c 1) : SplitSimpleLieAlgebras Φ F) =
      basis Φ F c := by
    simp only [basis, StructAlg.basis, Basis.coe_ofEquivFun]
  rw [hc, basis_mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [basis_mul_basis, StructAlg.sum_apply, Finset.sum_eq_single m (fun k _ hk => by
    simp only [StructAlg.smul_apply, basis, StructAlg.basis_apply, hk, ↓reduceIte, mul_zero])
    (by simp)]
  simp only [StructAlg.smul_apply, basis, StructAlg.basis_apply, ↓reduceIte, mul_one]

/-! ### The Lie instances of the small types -/

/-- For a Cartan type whose brackets pass `SplitSimpleLie.lieCheck`, the structure constants over a
commutative ring `R` vanish on the diagonal, are antisymmetric, and satisfy the Jacobi equations. -/
theorem tensor_lie_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) (R : Type*) [CommRing R] :
    (∀ a c, tensor t R a a c = 0) ∧ (∀ a b c, tensor t R a b c = -tensor t R b a c) ∧
      (∀ a b c e, ∑ m, tensor t R b c m * tensor t R a m e =
        ∑ m, tensor t R a b m * tensor t R m c e + ∑ m, tensor t R a c m * tensor t R b m e) :=
  SplitSimpleLie.lie_tensor_of_lieCheck h R fun _ _ _ => rfl

/-- For a Cartan type whose brackets pass `SplitSimpleLie.lieCheck`, the bracket is alternating. -/
theorem mul_self_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) {F : Type*} [Field F]
    [CharZero F] (x : SplitSimpleLieAlgebras t F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (fun i j k => (tensor_lie_of_lieCheck h F).2.1 j i k)
    (tensor_lie_of_lieCheck h F).1 x

/-- For a Cartan type whose brackets pass `SplitSimpleLie.lieCheck`, the bracket satisfies the
Jacobi identity in Leibniz form. -/
theorem leibniz_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) {F : Type*} [Field F]
    [CharZero F] (x y z : SplitSimpleLieAlgebras t F) : x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_tensor (tensor_lie_of_lieCheck h F).2.2 x y z

/-- For a Cartan type whose brackets pass `SplitSimpleLie.lieCheck`, the Killing form is Mathlib's
`killingForm` of the Lie algebra. -/
theorem splitSimpleLieKillingForm_eq_killingForm {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) {F : Type*} [Field F]
    [CharZero F] (x y : SplitSimpleLieAlgebras t F) :
    @killingForm F (SplitSimpleLieAlgebras t F) _
      (StructAlg.lieRing (mul_self_of_lieCheck h) (leibniz_of_lieCheck h))
      (StructAlg.lieAlgebra (mul_self_of_lieCheck h) (leibniz_of_lieCheck h)) x y =
      splitSimpleLieKillingForm t F x y 0 :=
  StructAlg.killingForm_eq_trace _ _ x y

/-- The brackets of `A_1` pass the check: the Jacobi identity holds. -/
theorem lieCheck_A1 : SplitSimpleLie.lieCheck (dim (.A 1)) (bracketBasis (.A 1)) = true := by
  decide +kernel

/-- The brackets of `A_2` pass the check: the Jacobi identity holds. -/
theorem lieCheck_A2 : SplitSimpleLie.lieCheck (dim (.A 2)) (bracketBasis (.A 2)) = true := by
  decide +kernel

/-- The brackets of `A_3` pass the check: the Jacobi identity holds. -/
theorem lieCheck_A3 : SplitSimpleLie.lieCheck (dim (.A 3)) (bracketBasis (.A 3)) = true := by
  decide +kernel

/-- The brackets of `B_2` pass the check: the Jacobi identity holds. -/
theorem lieCheck_B2 : SplitSimpleLie.lieCheck (dim (.B 2)) (bracketBasis (.B 2)) = true := by
  decide +kernel

/-- The brackets of `B_3` pass the check: the Jacobi identity holds. -/
theorem lieCheck_B3 : SplitSimpleLie.lieCheck (dim (.B 3)) (bracketBasis (.B 3)) = true := by
  decide +kernel

/-- The brackets of `C_3` pass the check: the Jacobi identity holds. -/
theorem lieCheck_C3 : SplitSimpleLie.lieCheck (dim (.C 3)) (bracketBasis (.C 3)) = true := by
  decide +kernel

/-- The brackets of `G_2` pass the check: the Jacobi identity holds. -/
theorem lieCheck_G2 : SplitSimpleLie.lieCheck (dim .G2) (bracketBasis .G2) = true := by
  decide +kernel

/-- `𝔤_{A_1}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRingA1 (F : Type*) [Field F] [CharZero F] :
    LieRing (SplitSimpleLieAlgebras (.A 1) F) :=
  StructAlg.lieRing (mul_self_of_lieCheck lieCheck_A1) (leibniz_of_lieCheck lieCheck_A1)

/-- `𝔤_{A_1}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebraA1 (F : Type*) [Field F] [CharZero F] :
    LieAlgebra F (SplitSimpleLieAlgebras (.A 1) F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck lieCheck_A1) (leibniz_of_lieCheck lieCheck_A1)

/-- `𝔤_{A_2}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRingA2 (F : Type*) [Field F] [CharZero F] :
    LieRing (SplitSimpleLieAlgebras (.A 2) F) :=
  StructAlg.lieRing (mul_self_of_lieCheck lieCheck_A2) (leibniz_of_lieCheck lieCheck_A2)

/-- `𝔤_{A_2}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebraA2 (F : Type*) [Field F] [CharZero F] :
    LieAlgebra F (SplitSimpleLieAlgebras (.A 2) F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck lieCheck_A2) (leibniz_of_lieCheck lieCheck_A2)

/-- `𝔤_{A_3}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRingA3 (F : Type*) [Field F] [CharZero F] :
    LieRing (SplitSimpleLieAlgebras (.A 3) F) :=
  StructAlg.lieRing (mul_self_of_lieCheck lieCheck_A3) (leibniz_of_lieCheck lieCheck_A3)

/-- `𝔤_{A_3}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebraA3 (F : Type*) [Field F] [CharZero F] :
    LieAlgebra F (SplitSimpleLieAlgebras (.A 3) F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck lieCheck_A3) (leibniz_of_lieCheck lieCheck_A3)

/-- `𝔤_{B_2}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRingB2 (F : Type*) [Field F] [CharZero F] :
    LieRing (SplitSimpleLieAlgebras (.B 2) F) :=
  StructAlg.lieRing (mul_self_of_lieCheck lieCheck_B2) (leibniz_of_lieCheck lieCheck_B2)

/-- `𝔤_{B_2}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebraB2 (F : Type*) [Field F] [CharZero F] :
    LieAlgebra F (SplitSimpleLieAlgebras (.B 2) F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck lieCheck_B2) (leibniz_of_lieCheck lieCheck_B2)

/-- `𝔤_{B_3}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRingB3 (F : Type*) [Field F] [CharZero F] :
    LieRing (SplitSimpleLieAlgebras (.B 3) F) :=
  StructAlg.lieRing (mul_self_of_lieCheck lieCheck_B3) (leibniz_of_lieCheck lieCheck_B3)

/-- `𝔤_{B_3}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebraB3 (F : Type*) [Field F] [CharZero F] :
    LieAlgebra F (SplitSimpleLieAlgebras (.B 3) F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck lieCheck_B3) (leibniz_of_lieCheck lieCheck_B3)

/-- `𝔤_{C_3}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRingC3 (F : Type*) [Field F] [CharZero F] :
    LieRing (SplitSimpleLieAlgebras (.C 3) F) :=
  StructAlg.lieRing (mul_self_of_lieCheck lieCheck_C3) (leibniz_of_lieCheck lieCheck_C3)

/-- `𝔤_{C_3}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebraC3 (F : Type*) [Field F] [CharZero F] :
    LieAlgebra F (SplitSimpleLieAlgebras (.C 3) F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck lieCheck_C3) (leibniz_of_lieCheck lieCheck_C3)

/-- `𝔤_{G_2}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRingG2 (F : Type*) [Field F] [CharZero F] :
    LieRing (SplitSimpleLieAlgebras .G2 F) :=
  StructAlg.lieRing (mul_self_of_lieCheck lieCheck_G2) (leibniz_of_lieCheck lieCheck_G2)

/-- `𝔤_{G_2}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebraG2 (F : Type*) [Field F] [CharZero F] :
    LieAlgebra F (SplitSimpleLieAlgebras .G2 F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck lieCheck_G2) (leibniz_of_lieCheck lieCheck_G2)

end SplitSimpleLieAlgebras

end Catalogue
