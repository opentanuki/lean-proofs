import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Commutator.Basic

/-! O000544 (Monster group). The Monster `𝕄` is defined through the Bimonster `𝕄 ≀ 2`. Let `W` be
the Coxeter group of the diagram `Y_{555}`, with sixteen generators `a`, `b_i`, `c_i`, `d_i`, `e_i`,
`f_i` for `i = 1, 2, 3`, each of order 2, in which the product of two generators has order 3 when
the diagram joins them and order 2 otherwise; the diagram joins `a` to `b_1`, `b_2`, and `b_3` and
has the three arms `b_i - c_i - d_i - e_i - f_i`. Ivanov and Norton proved that the quotient of
`W` by the spider relation `(a b_1 c_1 a b_2 c_2 a b_3 c_3)^10 = 1` is the Bimonster
`𝕄 ≀ 2 = (𝕄 × 𝕄) ⋊ 2`. Every generator is an involution outside `𝕄 × 𝕄`, hence conjugate to the
exchange of the two factors, whose centralizer is the diagonal copy of `𝕄` times a group of
order 2; so `𝕄` is isomorphic to the derived subgroup `[C(a), C(a)]` of the centralizer of `a`.
Lean takes this as the definition; the identification with the Monster rests on the theorem of
Ivanov and Norton, which is not formalized. -/

namespace Catalogue

namespace MonsterGroup

/-- The nodes of the diagram `Y_{555}`: `0` is the central node `a`, and for `i < 3` the nodes
`1 + 5 i, …, 5 + 5 i` are `b_{i+1}, c_{i+1}, d_{i+1}, e_{i+1}, f_{i+1}`, in order along the arm. -/
abbrev Node : Type := Fin 16

/-- Whether the diagram `Y_{555}` joins two nodes: `a` is joined to the first node of each arm,
and consecutive nodes of an arm are joined. -/
def joined (x y : Node) : Bool :=
  let adj (u v : ℕ) : Bool :=
    (u == 0 && (v == 1 || v == 6 || v == 11)) || (u != 0 && u % 5 != 0 && v == u + 1)
  adj x.val y.val || adj y.val x.val

/-- The generator of the free group on the nodes for a node. -/
def gen (x : Node) : FreeGroup Node := FreeGroup.of x

/-- The spider relator `(a b_1 c_1 a b_2 c_2 a b_3 c_3)^10`. -/
def spider : FreeGroup Node :=
  (gen 0 * gen 1 * gen 2 * gen 0 * gen 6 * gen 7 * gen 0 * gen 11 * gen 12) ^ 10

/-- The relators of the Bimonster: the square of every generator, `(xy)^3` for two generators
joined by the diagram and `(xy)^2` for two that are not, and the spider relator. -/
def relations : Set (FreeGroup Node) :=
  Set.range (fun x : Node => gen x ^ 2) ∪
    Set.range (fun p : Node × Node => (gen p.1 * gen p.2) ^ (if joined p.1 p.2 then 3 else 2)) ∪
    {spider}

/-- The Bimonster: the Coxeter group of `Y_{555}` modulo the spider relation, which Ivanov and
Norton proved isomorphic to the wreath product `𝕄 ≀ 2`. -/
abbrev Bimonster : Type := PresentedGroup relations

/-- The image of the generator `a` in the Bimonster. -/
def a : Bimonster := PresentedGroup.of 0

end MonsterGroup

/-- The Monster `𝕄`: the derived subgroup of the centralizer of the generator `a` in the
Bimonster. -/
abbrev MonsterGroup : Type :=
  ↥(commutator ↥(Subgroup.centralizer ({MonsterGroup.a} : Set MonsterGroup.Bimonster)))

end Catalogue
