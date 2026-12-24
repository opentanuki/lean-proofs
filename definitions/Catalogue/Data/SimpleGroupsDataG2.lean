import Catalogue.Support.SimpleGroupsLieType

/-! The structure constants of the Chevalley basis of the complex simple Lie algebra of type
$G_2$, of dimension 14 with 6 positive roots, used by the Chevalley groups of this type:
the Chevalley basis of the simple Lie algebra of type $G_2$ in GAP, the computer algebra system for
computational group theory, ordered as the root vectors of the positive roots in GAP's order, the
root vectors of the negative roots in the same order, and the coroots of the simple roots in
GAP's numbering of the simple roots. The codes are explained at
`Catalogue.SimpleGroupsLieType.ChevalleyData`. -/

namespace Catalogue.SimpleGroupsData.G2

/-- Codes 0 to 59 of the Chevalley basis of type $G_2$. -/
def codes0 : List ℕ :=
  [4135, 8246, 12357, 24777, 32891, 37002, 41113, 49158,
    53257, 1065047, 1077465, 1081447, 1093801, 1097755, 1101846, 2109531,
    2121755, 2125831, 2130121, 2130139, 2134118, 2142359, 2146345, 2150439,
    3170346, 3178502, 3182794, 3182811, 3186791, 3190921, 3194935, 4218937,
    4231175, 4235465, 4235481, 4239479, 4243525, 4247625, 5271625, 5275703,
    5279785, 5283863, 5288137, 5288154, 5296215, 6320265, 6324378, 6328491,
    6340714, 6344807, 7381177, 7389301, 7393402, 8425653, 8437895, 8441993,
    9486489, 10535083, 10539175, 11587769]

/-- The codes of the 60 nonzero structure constants `[b_i, b_j]` with `i < j` of the
Chevalley basis of type $G_2$. -/
def codes : List ℕ :=
  codes0

/-- The Chevalley basis of type $G_2$: dimension 14, 6 positive roots, and its structure
constants. -/
def data : SimpleGroupsLieType.ChevalleyData :=
  ⟨14, 6, codes⟩

end Catalogue.SimpleGroupsData.G2
