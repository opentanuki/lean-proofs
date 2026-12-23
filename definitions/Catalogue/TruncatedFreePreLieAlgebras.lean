import Catalogue.Support.LeibnizNilpotent

/-! The truncated free pre-Lie algebras on one generator and their maps: O000242 (Truncated free
pre-Lie algebras on one generator), M000492 (Grafting product of truncated rooted trees), M000745
(Truncated free pre-Lie algebra squaring), M000746 (Truncated free pre-Lie algebra commutator), and
M000747 (Truncated free pre-Lie algebra associator).

An unlabeled rooted tree is stored as its canonical level sequence: the depths of its vertices in
preorder, with the root at depth `0` and the subtrees of every vertex listed in decreasing
lexicographic order of their level sequences, which makes the sequence the lexicographically largest
one of the tree. As in the record, the basis of `𝒯_{≤N}` consists of the rooted trees with at most
`N` vertices, ordered by the number of vertices and then in decreasing lexicographic order of their
level sequences; `TruncatedFreePreLieAlgebras.basisTrees N` lists them, so the dimension is its
length. The product `S ↷ T := ∑_{v ∈ T} S →_v T` grafts the root of `S` as a new child onto every
vertex `v` of `T` and discards the trees with more than `N` vertices. No pre-Lie instance is given,
since the pre-Lie identity is not proved for all `N`; the tests check it for `N = 4` on the triples
of basis elements with distinct first two entries at which the associator is not zero. -/

namespace Catalogue

open OpenTanuki Module

namespace TruncatedFreePreLieAlgebras

/-- The lexicographic order of level sequences: `lexGE u v` holds when `u` comes after `v` or equals
it. -/
def lexGE : List ℕ → List ℕ → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => true
  | a :: u, b :: v => if a = b then lexGE u v else decide (b < a)

/-- Reading the depths after a root from the right: the part of a subtree that is still open and the
completed subtrees, each starting at depth `1`. -/
def splitAux : List ℕ → List ℕ × List (List ℕ)
  | [] => ([], [])
  | d :: rest =>
    let p := splitAux rest
    if d = 1 then ([], (d :: p.1) :: p.2) else (d :: p.1, p.2)

/-- The level sequences, with depths counted from the root, of the subtrees of the root of a tree
given by the depths `rest` of its vertices other than the root. -/
def subtrees (rest : List ℕ) : List (List ℕ) := (splitAux rest).2

/-- The canonical level sequence of a tree given by any level sequence, computed with `f` levels of
recursion: the subtrees of every vertex sorted in decreasing lexicographic order. -/
def normalize : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | f + 1, r :: rest =>
    r :: (((subtrees rest).map fun b => (normalize f (b.map (· - 1))).map (· + 1)).insertionSort
      fun u v => lexGE u v).flatten

/-- The tree `S →_v T` obtained by attaching the root of `S` as a new child of the vertex at the
position `v` of `T` in preorder, as a level sequence. -/
def graft (S T : List ℕ) (v : ℕ) : List ℕ :=
  T.take (v + 1) ++ S.map (· + T.getD v 0 + 1) ++ T.drop (v + 1)

/-- The trees `S →_v T` for all vertices `v` of `T`, with multiplicity, as canonical level
sequences. -/
def graftAll (S T : List ℕ) : List (List ℕ) :=
  (List.range T.length).map fun v => normalize (S.length + T.length) (graft S T v)

/-- The list without repeated adjacent entries. -/
def dedupAdj : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)

/-- The rooted trees with exactly `k` vertices, as canonical level sequences in decreasing
lexicographic order: every tree with `k + 1` vertices arises from one with `k` by attaching a leaf.
-/
def treesOfSize : ℕ → List (List ℕ)
  | 0 => []
  | 1 => [[0]]
  | k + 2 =>
    dedupAdj (((treesOfSize (k + 1)).flatMap fun T => graftAll [0] T).insertionSort
      fun u v => lexGE u v)

/-- The rooted trees with at most `N` vertices, ordered by the number of vertices and then in
decreasing lexicographic order of their canonical level sequences. -/
def basisTrees (N : ℕ) : List (List ℕ) := (List.range N).flatMap fun k => treesOfSize (k + 1)

/-- The structure constants of `𝒯_{≤N}`: the coefficient of the basis tree `U` in the product
`S ↷ T := ∑_{v ∈ T} S →_v T` of the basis trees `S` and `T` is the number of vertices `v` of `T`
with `S →_v T = U`. -/
def tensor (N : ℕ) (R : Type*) [CommRing R] :
    Tensor (basisTrees N).length (basisTrees N).length (basisTrees N).length R :=
  fun a b c =>
    (((graftAll ((basisTrees N).getD a []) ((basisTrees N).getD b [])).count
      ((basisTrees N).getD c []) : ℕ) : R)

end TruncatedFreePreLieAlgebras

/-- The truncated free pre-Lie algebra `𝒯_{≤N}` on one generator over a field `F`: the vector space
with basis the rooted trees with at most `N` vertices and the grafting product
`S ↷ T := ∑_{v ∈ T} S →_v T`, discarding trees with more than `N` vertices. -/
abbrev TruncatedFreePreLieAlgebras (N : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (TruncatedFreePreLieAlgebras.tensor N F)

/-- The basis of rooted trees of `𝒯_{≤N}`, ordered by the number of vertices and then in decreasing
lexicographic order of their canonical level sequences. -/
noncomputable def TruncatedFreePreLieAlgebras.basis (N : ℕ) (F : Type*) [Field F] :
    Basis (Fin (TruncatedFreePreLieAlgebras.basisTrees N).length) F
      (TruncatedFreePreLieAlgebras N F) :=
  StructAlg.basis

/-- The grafting product of `𝒯_{≤N}`, the bilinear map `(x, y) ↦ x ↷ y`. -/
noncomputable def truncatedPreLieGrafting (N : ℕ) (F : Type*) [Field F] :
    TruncatedFreePreLieAlgebras N F →ₗ[F] TruncatedFreePreLieAlgebras N F →ₗ[F]
      TruncatedFreePreLieAlgebras N F :=
  LinearMap.mul F (TruncatedFreePreLieAlgebras N F)

/-- Squaring in `𝒯_{≤N}`, `x ↦ x^2 := x ↷ x`: the coordinates of `x^2` in the basis of rooted trees
as polynomials in the coordinates of `x`. -/
noncomputable def truncatedPreLieSquaring (N : ℕ) (F : Type*) [Field F] :
    Fin (TruncatedFreePreLieAlgebras.basisTrees N).length →
      MvPolynomial (Fin (TruncatedFreePreLieAlgebras.basisTrees N).length) F :=
  diagonalPolynomial (TruncatedFreePreLieAlgebras.basis N F) (TruncatedFreePreLieAlgebras.basis N F)
    (LinearMap.mul F (TruncatedFreePreLieAlgebras N F))

/-- The commutator of `𝒯_{≤N}`, the bilinear map `(x, y) ↦ [x, y] := xy - yx` with `xy := x ↷ y`. -/
noncomputable def truncatedPreLieCommutator (N : ℕ) (F : Type*) [Field F] :
    TruncatedFreePreLieAlgebras N F →ₗ[F] TruncatedFreePreLieAlgebras N F →ₗ[F]
      TruncatedFreePreLieAlgebras N F :=
  commutatorMap F (TruncatedFreePreLieAlgebras N F)

/-- The associator of `𝒯_{≤N}`, the trilinear map `(x, y, z) ↦ (x, y, z) := (xy)z - x(yz)` with
`xy := x ↷ y`. -/
noncomputable def truncatedPreLieAssociator (N : ℕ) (F : Type*) [Field F] :
    TruncatedFreePreLieAlgebras N F →ₗ[F] TruncatedFreePreLieAlgebras N F →ₗ[F]
      TruncatedFreePreLieAlgebras N F →ₗ[F] TruncatedFreePreLieAlgebras N F :=
  associatorMap F (TruncatedFreePreLieAlgebras N F)

end Catalogue
