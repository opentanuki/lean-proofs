import Catalogue.GraphLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the graph Lie algebras against the records O000208 and M000458,
with values computed outside Lean from the record's brackets `[v_i, v_j] = z_{ij}` and `[v_j, v_i] =
-z_{ij}` for the edges `{i, j}` with `i < j` in lexicographic order: the edge lists, all structure
constants for a graph with four vertices and four edges and for the complete graph on three
vertices, and a bracket at a sample point over the field with seven elements. -/

namespace Catalogue.Tests.GraphLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The field with seven elements. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The graph on the vertices `1, 2, 3, 4` with the edges `{1, 2}`, `{1, 3}`, `{2, 3}`, and
`{3, 4}`. -/
def G : SimpleGraph (Fin 4) where
  Adj i j := ![![false, true, true, false], ![true, false, true, false], ![true, true, false, true], ![false, false, true, false]] i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (![![false, true, true, false], ![true, false, true, false], ![true, true, false, true], ![false, false, true, false]] i j = true))

/-- The edges of `G` in lexicographic order. -/
example : GraphLieAlgebras.edges G = [(0, 1), (0, 2), (1, 2), (2, 3)] := by
  decide

/-- The edges of the complete graph on three vertices, whose Lie algebra is the free two-step
nilpotent Lie algebra on three generators. -/
example : GraphLieAlgebras.edges (⊤ : SimpleGraph (Fin 3)) = [(0, 1), (0, 2), (1, 2)] := by
  decide

/-- The structure constants of `𝔫_G`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (4 + (GraphLieAlgebras.edges G).length), GraphLieAlgebras.tensor G ℤ a b c =
    tableEntry [(0, 1, 4, 1), (0, 2, 5, 1), (1, 0, 4, -1), (1, 2, 6, 1), (2, 0, 5, -1), (2, 1, 6, -1),
      (2, 3, 7, 1), (3, 2, 7, -1)] a b c := by
  decide

/-- The structure constants of the Lie algebra of the complete graph on three vertices. -/
example : ∀ a b c : Fin (3 + (GraphLieAlgebras.edges (⊤ : SimpleGraph (Fin 3))).length), GraphLieAlgebras.tensor (⊤ : SimpleGraph (Fin 3)) ℤ a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (1, 0, 3, -1), (1, 2, 5, 1), (2, 0, 4, -1), (2, 1, 5, -1)] a b c := by
  decide

/-- A bracket in `𝔫_G` over the field with seven elements. -/
example : ∀ k : Fin (4 + (GraphLieAlgebras.edges G).length),
    StructAlg.equivFun (graphLieBracket G (ZMod 7)
      (StructAlg.equivFun.symm fun i => [1, 5, 3, 5, 2, 6, 4, 6].getD i 0)
      (StructAlg.equivFun.symm fun i => [2, 5, 6, 3, 3, 1, 3, 2].getD i 0)) k = [0, 0, 0, 0, 2, 0, 1, 0].getD k 0 := by
  decide

end Catalogue.Tests.GraphLieAlgebras
