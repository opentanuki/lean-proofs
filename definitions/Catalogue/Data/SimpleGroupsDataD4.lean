import Catalogue.Support.SimpleGroupsLieType

/-! The structure constants of the Chevalley basis of the complex simple Lie algebra of type
$D_4$, of dimension 28 with 12 positive roots, used by the Chevalley groups of this type:
the Chevalley basis of the simple Lie algebra of type $D_4$ in GAP, the computer algebra system for
computational group theory, ordered as the root vectors of the positive roots in GAP's order, the
root vectors of the negative roots in the same order, and the coroots of the simple roots in
GAP's numbering of the simple roots. The codes are explained at
`Catalogue.SimpleGroupsLieType.ChevalleyData`. -/

namespace Catalogue.SimpleGroupsData.D4

/-- Codes 0 to 194 of the Chevalley basis of type $D_4$. -/
def codes0 : List ℕ :=
  [4167, 20599, 24711, 37031, 49545, 65753, 78105, 82217,
    90457, 98310, 102409, 1056855, 1060967, 1089719, 1102233, 1114311,
    1118441, 1122553, 1143145, 1146905, 1150998, 1155097, 1159193, 2113657,
    2121881, 2130089, 2154921, 2166999, 2175239, 2183463, 2187591, 2199593,
    2203686, 3162249, 3166361, 3174569, 3207609, 3219671, 3227911, 3232023,
    3236151, 3248185, 3256374, 4231353, 4243481, 4247559, 4260233, 4260249,
    4272361, 4276473, 4288855, 4292679, 4296775, 4300873, 4304969, 5275833,
    5296169, 5300247, 5312921, 5312937, 5320903, 5329145, 5337415, 5341273,
    5345367, 5349463, 5353561, 6320313, 6344761, 6352919, 6365593, 6365625,
    6373575, 6377705, 6385975, 6389865, 6393959, 6398057, 6402151, 7389273,
    7397447, 7405609, 7409671, 7418249, 7418265, 7418281, 7430393, 7434537,
    7438455, 7446647, 7450745, 8437865, 8450119, 8454201, 8462343, 8470921,
    8470937, 8470969, 8478953, 8483097, 8487047, 8495241, 8499335, 9494631,
    9498711, 9506873, 9510953, 9523609, 9523625, 9523641, 9527495, 9531657,
    9535641, 9543831, 9547927, 10535065, 10543239, 10547319, 10563641, 10567721,
    10571783, 10576265, 10576281, 10576297, 10576313, 10580183, 10584231, 10588329,
    10592423, 10596519, 11587753, 11600023, 11604103, 11608183, 11612265, 11616345,
    11620425, 11624471, 11628937, 11628954, 11628969, 11628985, 11636919, 12636425,
    12652857, 12656969, 12669289, 12681418, 12685511, 13689113, 13693225, 13721977,
    13730007, 13734106, 13738199, 13742295, 14745911, 14754135, 14762343, 14782695,
    14786794, 15794503, 15798615, 15806823, 15831287, 15839482, 16863607, 16875785,
    16879881, 16883975, 16888071, 17908087, 17924375, 17928473, 17932569, 17936663,
    18952567, 18972967, 18977065, 18981159, 18985257, 20021561, 20029753, 20033847,
    21070153, 21078343, 21082441, 22118743, 22126937, 22131033, 23167337, 23171431,
    23175529, 23179625, 24220025]

/-- The codes of the 195 nonzero structure constants `[b_i, b_j]` with `i < j` of the
Chevalley basis of type $D_4$. -/
def codes : List ℕ :=
  codes0

/-- The Chevalley basis of type $D_4$: dimension 28, 12 positive roots, and its structure
constants. -/
def data : SimpleGroupsLieType.ChevalleyData :=
  ⟨28, 12, codes⟩

/-- The images `π(j)` of the basis vectors under the Lie algebra automorphism `φ` of the triality symmetry of order three of the Dynkin diagram of type $D_4$, which permutes its three end nodes cyclically, with
`φ(b_j) = s_j b_{π(j)}` and `φ` fixing the root vectors of the simple roots and their negatives up to the
permutation of the simple roots. -/
def twistPerm : List ℕ :=
  [2, 1, 3, 0, 5, 6, 4, 9, 7, 8, 10, 11, 14, 13, 15, 12, 17, 18, 16, 21, 19, 20, 22, 23, 26, 25, 27, 24]

/-- The signs `s_j` of the automorphism `φ` of the triality symmetry of order three of the Dynkin diagram of type $D_4$, which permutes its three end nodes cyclically. -/
def twistSign : List ℤ :=
  [1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1]

/-- The images `π(j)` under the automorphism of the symmetry of order two of the Dynkin diagram of
type $D_4$ that exchanges two of its end nodes. -/
def twistPerm2 : List ℕ :=
  [0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12, 13, 15, 14, 16, 18, 17, 20, 19, 21, 22, 23, 24, 25, 27, 26]

/-- The signs `s_j` of the automorphism of the symmetry of order two of the Dynkin diagram of type
$D_4$ that exchanges two of its end nodes. -/
def twistSign2 : List ℤ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

end Catalogue.SimpleGroupsData.D4
