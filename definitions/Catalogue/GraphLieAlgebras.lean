import Catalogue.Support.LeibnizNilpotent
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The two-step nilpotent Lie algebras of graphs and their bracket: O000208 (Two-step nilpotent
Lie algebras of graphs) and M000458 (Bracket of a graph Lie algebra).

A finite simple graph `G` on the vertices `1, …, n` is a `SimpleGraph (Fin n)`, with the vertex
`i` at the index `i - 1`. The Lie algebra `𝔫_G(F)` is given by its structure constants in the basis
`v_1, …, v_n` followed by one element `z_{ij}` for each edge `{i, j}` with `i < j`, in
lexicographic order; the list `GraphLieAlgebras.edges G` holds these edges, so the dimension is
`n` plus its length. The product is the bracket. Every bracket
lies in the span of the `z_{ij}`, which bracket to zero with everything, so the bracket is a Lie
bracket. The definitions make sense for every graph, and the record asks for at least one edge. -/

namespace Catalogue

open OpenTanuki Module

namespace GraphLieAlgebras

/-- The edges `{i, j}` of `G` with `i < j` in lexicographic order, each given by the indices
`(i - 1, j - 1)` of its vertices. -/
def edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (ℕ × ℕ) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j ∧ G.Adj i j)).map fun j => ((i : ℕ), (j : ℕ))

/-- The coefficient of `z_e` in the bracket of the basis elements `v_a` and `v_b`, at the indices
`a` and `b`, for an edge `e = (i, j)`: `1` when `(a, b) = (i, j)`, `-1` when `(a, b) = (j, i)`,
and `0` otherwise. -/
def edgeSign (R : Type*) [CommRing R] (e : ℕ × ℕ) (a b : ℕ) : R :=
  (if (a, b) = e then 1 else 0) - (if (b, a) = e then 1 else 0)

/-- The structure constants of `𝔫_G`: with `v_i` at the index `i - 1` and `z_{ij}` at the index
`n + t` for the position `t` of `{i, j}` in `edges G`, the only nonzero brackets of basis
elements are `[v_i, v_j] := z_{ij}` and `[v_j, v_i] := -z_{ij}`, with coefficients given by
`edgeSign`. -/
def tensor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    Tensor (n + (edges G).length) (n + (edges G).length) (n + (edges G).length) R :=
  fun a b c =>
    if (a : ℕ) < n ∧ (b : ℕ) < n ∧ n ≤ (c : ℕ) then
      edgeSign R ((edges G).getD (c - n) (0, 0)) a b
    else 0

end GraphLieAlgebras

/-- The Lie algebra `𝔫_G(F)` of a finite simple graph `G` on the vertices `1, …, n` over a field
`F`: the Lie algebra with basis `v_1, …, v_n` followed by `z_{ij}` for the edges `{i, j}` with
`i < j` in lexicographic order, whose only nonzero brackets of basis elements are
`[v_i, v_j] := z_{ij}` and `[v_j, v_i] := -z_{ij}`, the product of this type. -/
abbrev GraphLieAlgebras {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : Type*)
    [Field F] : Type _ :=
  StructAlg F (GraphLieAlgebras.tensor G F)

/-- The basis `v_1, …, v_n, z_{ij}, …` of `𝔫_G(F)`, with the edges in lexicographic order. -/
noncomputable def GraphLieAlgebras.basis {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Type*) [Field F] :
    Basis (Fin (n + (GraphLieAlgebras.edges G).length)) F (GraphLieAlgebras G F) :=
  StructAlg.basis

namespace GraphLieAlgebras

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The structure constants are alternating. -/
theorem tensor_swap (R : Type*) [CommRing R] (a b c : Fin (n + (edges G).length)) :
    tensor G R b a c = -tensor G R a b c := by
  simp only [tensor]
  split_ifs with h1 h2 h2
  · exact (neg_sub _ _).symm
  · exact absurd ⟨h1.2.1, h1.1, h1.2.2⟩ h2
  · exact absurd ⟨h2.2.1, h2.1, h2.2.2⟩ h1
  · simp

/-- The bracket of a basis element with itself is zero. -/
theorem tensor_self (R : Type*) [CommRing R] (a c : Fin (n + (edges G).length)) :
    tensor G R a a c = 0 := by
  simp only [tensor, edgeSign, sub_self, ite_self]

/-- A product of basis elements is a combination of the `z_{ij}`, which bracket to zero with every
basis element. -/
theorem tensor_central (R : Type*) [CommRing R] (a b c : Fin (n + (edges G).length))
    (h : tensor G R a b c ≠ 0) (k l : Fin (n + (edges G).length)) :
    tensor G R c k l = 0 ∧ tensor G R k c l = 0 := by
  have hc : n ≤ (c : ℕ) := by
    by_contra hc
    apply h
    simp only [tensor]
    split_ifs with h'
    · exact absurd h'.2.2 hc
    · rfl
  constructor
  · simp only [tensor]
    split_ifs with h'
    · exact absurd h'.1 (by omega)
    · rfl
  · simp only [tensor]
    split_ifs with h'
    · exact absurd h'.2.1 (by omega)
    · rfl

/-- The bracket of `𝔫_G(F)` is alternating. -/
theorem mul_self (F : Type*) [Field F] (x : GraphLieAlgebras G F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (tensor_swap G F) (tensor_self G F) x

/-- The bracket of `𝔫_G(F)` satisfies the Jacobi identity in Leibniz form, since every product of
three elements vanishes. -/
theorem leibniz (F : Type*) [Field F] (x y z : GraphLieAlgebras G F) :
    x * (y * z) = x * y * z + y * (x * z) := by
  have h1 := StructAlg.mul_mul_eq_zero (fun a b c h k l => (tensor_central G F a b c h k l).1)
  have h2 := StructAlg.mul_mul_eq_zero' (fun b c a h i l => (tensor_central G F b c a h i l).2)
  rw [h2, h2, h1, add_zero]

end GraphLieAlgebras

/-- `𝔫_G(F)` is a Lie ring whose bracket is its product. -/
instance GraphLieAlgebras.instLieRing {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Type*) [Field F] : LieRing (GraphLieAlgebras G F) :=
  StructAlg.lieRing (GraphLieAlgebras.mul_self G F) (GraphLieAlgebras.leibniz G F)

/-- `𝔫_G(F)` is a Lie algebra over `F`. -/
instance GraphLieAlgebras.instLieAlgebra {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Type*) [Field F] : LieAlgebra F (GraphLieAlgebras G F) :=
  StructAlg.lieAlgebra (GraphLieAlgebras.mul_self G F) (GraphLieAlgebras.leibniz G F)

/-- The bracket of `𝔫_G(F)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def graphLieBracket {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Type*) [Field F] :
    GraphLieAlgebras G F →ₗ[F] GraphLieAlgebras G F →ₗ[F] GraphLieAlgebras G F :=
  LinearMap.mul F (GraphLieAlgebras G F)

/-- The bracket map of `𝔫_G(F)` is the Lie bracket. -/
theorem graphLieBracket_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : Type*)
    [Field F] (x y : GraphLieAlgebras G F) : graphLieBracket G F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
