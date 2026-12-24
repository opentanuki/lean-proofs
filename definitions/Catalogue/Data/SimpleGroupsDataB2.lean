import Catalogue.Support.SimpleGroupsLieType

/-! The structure constants of the Chevalley basis of the complex simple Lie algebra of type
$B_2$, of dimension 10 with 4 positive roots, used by the Chevalley groups of this type:
the Chevalley basis of the simple Lie algebra of type $B_2$ in GAP, the computer algebra system for
computational group theory, ordered as the root vectors of the positive roots in GAP's order, the
root vectors of the negative roots in the same order, and the coroots of the simple roots in
GAP's numbering of the simple roots. The codes are explained at
`Catalogue.SimpleGroupsLieType.ChevalleyData`. -/

namespace Catalogue.SimpleGroupsData.B2

/-- Codes 0 to 29 of the Chevalley basis of type $B_2$. -/
def codes0 : List ℕ :=
  [4137, 16521, 24663, 32774, 36874, 1056822, 1069209, 1073226,
    1077353, 1081369, 1085462, 2113559, 2117642, 2121866, 2121881, 2125911,
    2129959, 3166249, 3170327, 3174537, 3174553, 3182646, 4214887, 4227146,
    4231238, 5267578, 5275735, 5279834, 6324329, 7377018]

/-- The codes of the 30 nonzero structure constants `[b_i, b_j]` with `i < j` of the
Chevalley basis of type $B_2$. -/
def codes : List ℕ :=
  codes0

/-- The Chevalley basis of type $B_2$: dimension 10, 4 positive roots, and its structure
constants. -/
def data : SimpleGroupsLieType.ChevalleyData :=
  ⟨10, 4, codes⟩

end Catalogue.SimpleGroupsData.B2
