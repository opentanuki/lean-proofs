import Catalogue.Support.LeibnizNilpotent

/-! The free nilpotent Lie algebras and their bracket: O000207 (Free nilpotent Lie algebras) and
M000457 (Free nilpotent Lie bracket).

The algebra `𝔣_{r,c}(F)` is the free Lie algebra on `x_1, …, x_r` modulo its parts of degree above
`c`. It is given by its structure constants in the record's Hall basis, and its product is its
bracket: the Hall elements are the letters `x_1 < ⋯ < x_r` and the brackets `[a, b]` of Hall
elements with `a < b` such that `u ≤ a` when `b = [u, v]`, ordered by degree and then
lexicographically by the positions of `a` and then of `b`. For two generators this gives
`x, y, [x, y], [x, [x, y]], [y, [x, y]]` in degrees at most three, as in the record. The bracket of
two Hall elements is rewritten in the Hall basis by the Jacobi identity
`[a, [u, v]] = [[a, u], v] + [u, [a, v]]`, with the parts of degree above `c` dropped. The tests
compare the dimensions with Witt's formula and the structure constants with those computed in the
free associative algebra for small `r` and `c`, and check the Jacobi identity on basis elements of
`𝔣_{2,3}` and `𝔣_{2,4}`; no Lie ring instance is given, since the Jacobi identity is not proved for
all `r` and `c`. -/

namespace Catalogue

open OpenTanuki Module

namespace FreeNilpotentLieAlgebras

/-- Bracket expressions in the letters `x_1, …, x_r`, with `x_{i+1}` the leaf `i`. -/
inductive Tree
  /-- The letter `x_{i+1}`. -/
  | leaf (i : ℕ)
  /-- The bracket `[a, b]`. -/
  | node (a b : Tree)
  deriving DecidableEq

/-- The degree of a bracket expression, its number of letters. -/
def Tree.deg : Tree → ℕ
  | .leaf _ => 1
  | .node a b => a.deg + b.deg

/-- The condition on the second factor `b` of a Hall element `[a, b]`: `u ≤ a` in the order of `L`
when `b = [u, v]`, and no condition when `b` is a letter. -/
def secondOK (L : List Tree) (a b : Tree) : Bool :=
  match b with
  | .leaf _ => true
  | .node u _ => decide (L.idxOf u ≤ L.idxOf a)

/-- The Hall elements of degree `d ≥ 2` formed from the list `L` of the Hall elements of lower
degree, in lexicographic order of `(a, b)`: the brackets `[a, b]` with `a < b` in the order of `L`
and with `u ≤ a` when `b = [u, v]`. -/
def newOfDegree (L : List Tree) (d : ℕ) : List Tree :=
  L.flatMap fun a => L.filterMap fun b =>
    if a.deg + b.deg = d ∧ L.idxOf a < L.idxOf b ∧ secondOK L a b = true then
      some (.node a b)
    else none

/-- The Hall elements of degree at most `c` in the letters `x_1, …, x_r`, ordered by degree and then
lexicographically by `(a, b)`. -/
def hallList (r c : ℕ) : List Tree :=
  (List.range c).foldl (fun L d => L ++ newOfDegree L (d + 2)) ((List.range r).map .leaf) |>.filter
    fun t => t.deg ≤ c

/-- The bracket `[a, b]` of two Hall elements as a combination of Hall elements, a list of terms
`(h, k)` standing for `k h`, computed with `f` levels of recursion: zero above degree `c` or when
`a = b`, `-[b, a]` when `b < a`, the Hall element `[a, b]` when it is one, and otherwise, for
`b = [u, v]` with `a < u`, the Jacobi identity `[a, [u, v]] = [[a, u], v] + [u, [a, v]]`. -/
def bracket (H : List Tree) (c : ℕ) : ℕ → Tree → Tree → List (Tree × ℤ)
  | 0, _, _ => []
  | f + 1, a, b =>
    if c < a.deg + b.deg ∨ H.idxOf a = H.idxOf b then []
    else if H.idxOf b < H.idxOf a then (bracket H c f b a).map fun t => (t.1, -t.2)
    else
      match b with
      | .leaf _ => [(.node a b, 1)]
      | .node u v =>
        if H.idxOf u ≤ H.idxOf a then [(.node a b, 1)]
        else
          ((bracket H c f a u).flatMap fun t =>
              (bracket H c f t.1 v).map fun s => (s.1, t.2 * s.2)) ++
            ((bracket H c f a v).flatMap fun t =>
              (bracket H c f u t.1).map fun s => (s.1, t.2 * s.2))

/-- The structure constants of `𝔣_{r,c}`: the coefficient of the Hall element at the index `k` in
the bracket of the Hall elements at the indices `i` and `j`. -/
def tensor (r c : ℕ) (R : Type*) [CommRing R] :
    Tensor (hallList r c).length (hallList r c).length (hallList r c).length R :=
  fun i j k =>
    let H := hallList r c
    ((((bracket H c ((H.length + 1) ^ 2) (H.getD i (.leaf 0)) (H.getD j (.leaf 0))).filter
      fun t => t.1 = H.getD k (.leaf 0)).map fun t => t.2).sum : R)

end FreeNilpotentLieAlgebras

/-- The free nilpotent Lie algebra `𝔣_{r,c}(F)` of rank `r` and class `c` over a field `F`: the free
Lie algebra on `x_1, …, x_r` modulo its parts of degree above `c`, with the Hall basis and the
bracket as product. -/
abbrev FreeNilpotentLieAlgebras (r c : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (FreeNilpotentLieAlgebras.tensor r c F)

/-- The Hall basis of `𝔣_{r,c}(F)`, ordered by degree and then lexicographically. -/
noncomputable def FreeNilpotentLieAlgebras.basis (r c : ℕ) (F : Type*) [Field F] :
    Basis (Fin (FreeNilpotentLieAlgebras.hallList r c).length) F (FreeNilpotentLieAlgebras r c F) :=
  StructAlg.basis

/-- The bracket of `𝔣_{r,c}(F)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`FreeNilpotentLieAlgebras r c F`. -/
noncomputable def freeNilpotentLieBracket (r c : ℕ) (F : Type*) [Field F] :
    FreeNilpotentLieAlgebras r c F →ₗ[F] FreeNilpotentLieAlgebras r c F →ₗ[F]
      FreeNilpotentLieAlgebras r c F :=
  LinearMap.mul F (FreeNilpotentLieAlgebras r c F)

end Catalogue
