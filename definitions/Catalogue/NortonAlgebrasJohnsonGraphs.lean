import Catalogue.Support.JordanNonassociative

/-! The Norton algebras of the Johnson graphs `J(n, 2)` and their maps: O000224 (Norton algebras of
the
Johnson graphs J(n,2)), M000474 (Norton product of the Johnson graphs J(n,2)), M000710 (Johnson
graph Norton algebra squaring), and M000711 (Johnson graph Norton algebra associator).

Number the points `0, …, n - 1`, so that the record's point `i` is the point `i - 1` here. A
weighting `f` of the edges `{i, j}` of the complete graph lies in `V` when all its row sums `∑_{j ≠
i} f({i, j})` vanish. The record fixes no basis of `V`; here the coordinates of `f ∈ V` are its
values on the edges `{i, j}` with `1 ≤ i < j ≤ n - 1` other than `{1, 2}` (in the record's numbering
from `1`, the edges `{i, j}` with `2 ≤ i < j ≤ n` other than `{2, 3}`), in lexicographic order, the
list `coordEdges n` of `n (n - 3) / 2` edges, so that the basis element `f_s` is the weighting in
`V` that is `1` on the edge `s` and `0` on the other edges of `coordEdges n`. The remaining `n`
edges `{0, 1}, {0, 2}, {1, 2}` and `{0, k}` for `k ≥ 3` carry the values that make the row sums
vanish, `extend n x`: the row sum at `k ≥ 3` gives `f({0, k})`, and those at `1`, `2`, and `0` give
`f({1, 2})`, `f({0, 1})`, and `f({0, 2})`. The Norton product is `f ⋆ g := π(f ∘ g)` with the
record's projection `π(h)({i, j}) = h({i, j}) - u_i - u_j`, `u_i := (s_i - σ/(2n - 2))/(n - 2)`,
where `s_i` are the row sums of `h` and `σ := ∑ i, s_i`. The record takes `n ≥ 4` and a field `F` of
characteristic zero, here `[CharZero F]`; the definitions are stated for every `n` and agree with
the record for `n ≥ 4`. The squaring map takes as variables the coordinates of its input in this
basis. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

namespace NortonAlgebrasJohnsonGraphs

/-- The coordinate edges `{i, j}` with `1 ≤ i < j < n` other than `{1, 2}`, in lexicographic
order. -/
def coordEdges (n : ℕ) : List (ℕ × ℕ) :=
  (upperPairs n).filter fun e => 1 ≤ e.1 ∧ e ≠ (1, 2)

/-- The coordinate of a vector `x` with index `k`, and `0` when `k` is out of range. -/
def coordAt {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (k : ℕ) : F :=
  if h : k < d then x ⟨k, h⟩ else 0

/-- The value on the coordinate edge `{i, j}` (with `i < j`) of the weighting with coordinates `x`:
the coordinate at the position of `(i, j)` in `coordEdges n`. -/
def edgeValue (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (i j : ℕ) : F :=
  coordAt x ((coordEdges n).idxOf (i, j))

/-- The weighting `f ∈ V` with coordinates `x`, at the edge `{i, j}` with `i < j`: the coordinate on
a coordinate edge, `f({0, k}) := -∑_{l ∉ {0, k}} f({l, k})` for `k ≥ 3`, and, with
`A_1 := ∑_{l ≥ 3} f({1, l})`, `A_2 := ∑_{l ≥ 3} f({2, l})`, and `P := ∑_{k ≥ 3} f({0, k})`,
`f({1, 2}) := (P - A_1 - A_2) / 2`, `f({0, 1}) := -A_1 - f({1, 2})`, and
`f({0, 2}) := -A_2 - f({1, 2})`. -/
def extend (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (i j : ℕ) : F :=
  let v : ℕ → ℕ → F := fun a b => edgeValue n x (min a b) (max a b)
  let f0 : ℕ → F := fun k => -∑ l ∈ range n, if l ≠ 0 ∧ l ≠ k then v l k else 0
  let A1 := ∑ l ∈ range n, if 3 ≤ l then v 1 l else 0
  let A2 := ∑ l ∈ range n, if 3 ≤ l then v 2 l else 0
  let P := ∑ k ∈ range n, if 3 ≤ k then f0 k else 0
  let f12 := (P - A1 - A2) / 2
  if 1 ≤ i ∧ (i, j) ≠ (1, 2) then v i j
  else if i = 0 ∧ 3 ≤ j then f0 j
  else if (i, j) = (1, 2) then f12
  else if (i, j) = (0, 1) then -A1 - f12
  else -A2 - f12

/-- The orthogonal projection `π(h)({i, j}) := h({i, j}) - u_i - u_j` onto `V` of a weighting `h`
(given at the edges `{a, b}` with `a < b`), with `u_i := (s_i - σ/(2n - 2))/(n - 2)`, the row sums
`s_i := ∑_{j ≠ i} h({i, j})`, and `σ := ∑ i, s_i`. -/
def proj (n : ℕ) {F : Type*} [Field F] (h : ℕ → ℕ → F) (i j : ℕ) : F :=
  let s : ℕ → F := fun a => ∑ l ∈ range n, if l ≠ a then h (min a l) (max a l) else 0
  let σ := ∑ a ∈ range n, s a
  let u : ℕ → F := fun a => (s a - σ / (2 * n - 2)) / (n - 2)
  h i j - u i - u j

/-- The structure constants of the Norton algebra in the basis `f_s`: the values on the
coordinate edges of `π(f_a ∘ f_b)`, where `∘` is the entrywise product. -/
def tensor (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    Tensor (n * (n - 3) / 2) (n * (n - 3) / 2) (n * (n - 3) / 2) F :=
  fun a b c =>
    proj n (fun i j => extend n (Pi.single a (1 : F)) i j * extend n (Pi.single b (1 : F)) i j)
      ((coordEdges n).getD c (0, 0)).1 ((coordEdges n).getD c (0, 0)).2

end NortonAlgebrasJohnsonGraphs

/-- The Norton algebra `N(J(n, 2), V_2)` over a field `F`: the space `V` of the weightings of the
edges of the complete graph on `n` points with zero row sums, with the Norton product
`f ⋆ g := π(f ∘ g)`, in the basis of the weightings `f_s` of `V` that are `1` on one coordinate
edge `s` and `0` on the others. -/
abbrev NortonAlgebrasJohnsonGraphs (n : ℕ) (F : Type*) [Field F] [CharZero F] : Type _ :=
  StructAlg F (NortonAlgebrasJohnsonGraphs.tensor n F)

/-- The basis `f_s` of `N(J(n, 2), V_2)`, for the coordinate edges `s` in lexicographic order. -/
noncomputable def NortonAlgebrasJohnsonGraphs.basis (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    Basis (Fin (n * (n - 3) / 2)) F (NortonAlgebrasJohnsonGraphs n F) :=
  StructAlg.basis

/-- The Norton product of `N(J(n, 2), V_2)`, the bilinear map `(x, y) ↦ x ⋆ y`. -/
noncomputable def nortonJohnsonProduct (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    NortonAlgebrasJohnsonGraphs n F →ₗ[F] NortonAlgebrasJohnsonGraphs n F →ₗ[F]
      NortonAlgebrasJohnsonGraphs n F :=
  LinearMap.mul F (NortonAlgebrasJohnsonGraphs n F)

/-- Squaring in `N(J(n, 2), V_2)`, `x ↦ x^2 := x ⋆ x = π(x ∘ x)`: the coordinates of `x^2` as
polynomials in the coordinates of `x`. -/
noncomputable def nortonJohnsonSquaring (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    Fin (n * (n - 3) / 2) → MvPolynomial (Fin (n * (n - 3) / 2)) F :=
  diagonalPolynomial (NortonAlgebrasJohnsonGraphs.basis n F) (NortonAlgebrasJohnsonGraphs.basis n F)
    (LinearMap.mul F (NortonAlgebrasJohnsonGraphs n F))

/-- The associator `(x, y, z) := (x ⋆ y) ⋆ z - x ⋆ (y ⋆ z)` of `N(J(n, 2), V_2)`, a trilinear
map. -/
noncomputable def nortonJohnsonAssociator (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    NortonAlgebrasJohnsonGraphs n F →ₗ[F] NortonAlgebrasJohnsonGraphs n F →ₗ[F]
      NortonAlgebrasJohnsonGraphs n F →ₗ[F] NortonAlgebrasJohnsonGraphs n F :=
  associatorMap F (NortonAlgebrasJohnsonGraphs n F)

end Catalogue
