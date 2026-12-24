import OpenTanuki.GroupTheory.PermGroup
import Catalogue.Properties.Support.PermCodes
import Mathlib.Data.Fin.VecNotation

/-! Permutation representations of the exceptional Coxeter groups `W(E_6)`, `W(E_7)`, `W(E_8)`, `W(F_4)`,
`W(G_2)`, `W(H_3)`, and `W(H_4)` on the cosets of a maximal parabolic subgroup, computed with GAP, the
computer algebra system for computational group theory (`code/coxeter_permutations.g`), and,
for the groups whose rotation subgroup is perfect, words in the generators `s_1 s_i` of the
rotation subgroup that express each generator as a commutator. The images of the simple
reflections are checked against the Coxeter relations in the property modules. -/

namespace Catalogue.Properties.CoxeterGroupsData

open OpenTanuki.GroupTheory Catalogue.Properties

/-- The image of the simple reflection `s_1` of `W(E_6)` as a permutation of the `27` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e6s0 : Equiv.Perm (Fin 27) where
  toFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 11, 10, 15, 14, 13, 17, 16, 19, 18, 21, 20, 22, 23, 24, 25, 26]
  invFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 11, 10, 15, 14, 13, 17, 16, 19, 18, 21, 20, 22, 23, 24, 25, 26]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_2` of `W(E_6)` as a permutation of the `27` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e6s1 : Equiv.Perm (Fin 27) where
  toFun := ![0, 1, 2, 4, 3, 6, 5, 9, 8, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 18, 19, 23, 22, 24, 25, 26]
  invFun := ![0, 1, 2, 4, 3, 6, 5, 9, 8, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 18, 19, 23, 22, 24, 25, 26]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_3` of `W(E_6)` as a permutation of the `27` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e6s2 : Equiv.Perm (Fin 27) where
  toFun := ![0, 2, 1, 3, 4, 5, 6, 7, 10, 9, 8, 13, 12, 11, 16, 15, 14, 17, 18, 22, 20, 23, 19, 21, 24, 25, 26]
  invFun := ![0, 2, 1, 3, 4, 5, 6, 7, 10, 9, 8, 13, 12, 11, 16, 15, 14, 17, 18, 22, 20, 23, 19, 21, 24, 25, 26]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_4` of `W(E_6)` as a permutation of the `27` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e6s3 : Equiv.Perm (Fin 27) where
  toFun := ![0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 13, 14, 15, 18, 19, 16, 17, 20, 21, 22, 24, 23, 25, 26]
  invFun := ![0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 13, 14, 15, 18, 19, 16, 17, 20, 21, 22, 24, 23, 25, 26]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_5` of `W(E_6)` as a permutation of the `27` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e6s4 : Equiv.Perm (Fin 27) where
  toFun := ![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 14, 12, 16, 11, 17, 13, 15, 18, 19, 20, 21, 22, 23, 25, 24, 26]
  invFun := ![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 14, 12, 16, 11, 17, 13, 15, 18, 19, 20, 21, 22, 23, 25, 24, 26]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_6` of `W(E_6)` as a permutation of the `27` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e6s5 : Equiv.Perm (Fin 27) where
  toFun := ![0, 1, 2, 3, 4, 7, 9, 5, 11, 6, 13, 8, 15, 10, 14, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 25]
  invFun := ![0, 1, 2, 3, 4, 7, 9, 5, 11, 6, 13, 8, 15, 10, 14, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 25]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The images of the simple reflections of `W(E_6)`. -/
def e6 : Fin 6 → Equiv.Perm (Fin 27) := ![e6s0, e6s1, e6s2, e6s3, e6s4, e6s5]

/-- Words `x, y` in the generators `s_1 s_2, …, s_1 s_6` of the rotation subgroup of `W(E_6)` with `s_1 s_i = [x, y]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def e6Words : List (List (GroupWord 5 × GroupWord 5)) :=
  [[([(1, true), (0, true), (2, true), (1, true), (0, true), (2, true), (3, true), (2, true), (1, false), (4, true), (3, true), (2, true), (1, true)], [(3, false), (4, false), (0, false), (3, true), (2, true), (4, true), (1, true), (2, true), (1, true), (0, false), (1, false), (1, false)])], [([(1, false), (2, true), (1, true), (0, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true)], [(1, false), (2, true), (4, false), (4, false), (2, false), (0, true), (4, false), (1, false), (4, true), (2, false), (3, false), (0, true)])], [([(1, true)], [(0, true), (0, true), (1, true), (2, false), (4, false), (3, true), (3, true), (3, true), (4, false), (1, true), (1, true), (4, true)])], [([(1, true), (2, true), (1, true), (0, true), (2, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true), (0, true), (4, true), (3, true)], [(4, false), (2, false), (0, false), (2, true), (0, true), (1, true), (1, true), (2, false), (1, true), (0, true), (4, true), (1, false)])], [([(1, true), (2, true), (1, false), (0, true), (3, true), (2, true), (1, true), (0, true), (2, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true), (0, true), (4, true), (3, true), (2, true)], [(4, false), (1, true), (3, true), (4, true), (1, true), (3, false), (4, false), (2, true), (0, true), (3, true), (3, true), (2, true)])]]

/-- The image of the simple reflection `s_1` of `W(E_7)` as a permutation of the `56` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e7s0 : Equiv.Perm (Fin 56) where
  toFun := ![0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 11, 10, 14, 13, 12, 17, 16, 15, 21, 19, 20, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 35, 36, 34, 40, 39, 38, 43, 42, 41, 45, 44, 47, 46, 49, 48, 50, 51, 52, 53, 54, 55]
  invFun := ![0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 11, 10, 14, 13, 12, 17, 16, 15, 21, 19, 20, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 35, 36, 34, 40, 39, 38, 43, 42, 41, 45, 44, 47, 46, 49, 48, 50, 51, 52, 53, 54, 55]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_2` of `W(E_7)` as a permutation of the `56` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e7s1 : Equiv.Perm (Fin 56) where
  toFun := ![0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 20, 21, 19, 25, 24, 23, 28, 29, 26, 27, 32, 31, 30, 36, 34, 35, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 46, 47, 51, 50, 52, 53, 54, 55]
  invFun := ![0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 20, 21, 19, 25, 24, 23, 28, 29, 26, 27, 32, 31, 30, 36, 34, 35, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 46, 47, 51, 50, 52, 53, 54, 55]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_3` of `W(E_7)` as a permutation of the `56` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e7s2 : Equiv.Perm (Fin 56) where
  toFun := ![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 13, 12, 11, 16, 15, 14, 20, 18, 19, 17, 24, 22, 23, 21, 25, 26, 27, 28, 29, 30, 34, 32, 33, 31, 38, 36, 37, 35, 41, 40, 39, 44, 43, 42, 45, 46, 50, 48, 51, 47, 49, 52, 53, 54, 55]
  invFun := ![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 13, 12, 11, 16, 15, 14, 20, 18, 19, 17, 24, 22, 23, 21, 25, 26, 27, 28, 29, 30, 34, 32, 33, 31, 38, 36, 37, 35, 41, 40, 39, 44, 43, 42, 45, 46, 50, 48, 51, 47, 49, 52, 53, 54, 55]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_4` of `W(E_7)` as a permutation of the `56` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e7s3 : Equiv.Perm (Fin 56) where
  toFun := ![0, 1, 2, 4, 3, 5, 6, 10, 8, 11, 7, 9, 12, 13, 14, 15, 19, 17, 18, 16, 23, 21, 22, 20, 27, 25, 26, 24, 31, 29, 30, 28, 35, 33, 34, 32, 39, 37, 38, 36, 40, 41, 42, 43, 46, 47, 44, 45, 48, 49, 50, 52, 51, 53, 54, 55]
  invFun := ![0, 1, 2, 4, 3, 5, 6, 10, 8, 11, 7, 9, 12, 13, 14, 15, 19, 17, 18, 16, 23, 21, 22, 20, 27, 25, 26, 24, 31, 29, 30, 28, 35, 33, 34, 32, 39, 37, 38, 36, 40, 41, 42, 43, 46, 47, 44, 45, 48, 49, 50, 52, 51, 53, 54, 55]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_5` of `W(E_7)` as a permutation of the `56` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e7s4 : Equiv.Perm (Fin 56) where
  toFun := ![0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 12, 14, 10, 16, 11, 15, 13, 17, 18, 19, 20, 21, 22, 26, 24, 28, 23, 30, 25, 32, 27, 31, 29, 33, 34, 35, 36, 37, 38, 42, 40, 44, 39, 45, 41, 43, 46, 47, 48, 49, 50, 51, 53, 52, 54, 55]
  invFun := ![0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 12, 14, 10, 16, 11, 15, 13, 17, 18, 19, 20, 21, 22, 26, 24, 28, 23, 30, 25, 32, 27, 31, 29, 33, 34, 35, 36, 37, 38, 42, 40, 44, 39, 45, 41, 43, 46, 47, 48, 49, 50, 51, 53, 52, 54, 55]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_6` of `W(E_7)` as a permutation of the `56` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e7s5 : Equiv.Perm (Fin 56) where
  toFun := ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 13, 17, 12, 20, 14, 18, 23, 16, 21, 25, 19, 24, 22, 26, 27, 28, 29, 33, 31, 36, 30, 34, 39, 32, 37, 41, 35, 43, 38, 42, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 53, 55]
  invFun := ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 13, 17, 12, 20, 14, 18, 23, 16, 21, 25, 19, 24, 22, 26, 27, 28, 29, 33, 31, 36, 30, 34, 39, 32, 37, 41, 35, 43, 38, 42, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 53, 55]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_7` of `W(E_7)` as a permutation of the `56` cosets of a maximal parabolic subgroup, in one-line notation. -/
def e7s6 : Equiv.Perm (Fin 56) where
  toFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 16, 21, 15, 19, 24, 17, 22, 27, 20, 29, 30, 23, 32, 25, 26, 35, 28, 33, 38, 31, 36, 40, 34, 39, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 54]
  invFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 16, 21, 15, 19, 24, 17, 22, 27, 20, 29, 30, 23, 32, 25, 26, 35, 28, 33, 38, 31, 36, 40, 34, 39, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 54]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The images of the simple reflections of `W(E_7)`. -/
def e7 : Fin 7 → Equiv.Perm (Fin 56) := ![e7s0, e7s1, e7s2, e7s3, e7s4, e7s5, e7s6]

/-- Words `x, y` in the generators `s_1 s_2, …, s_1 s_7` of the rotation subgroup of `W(E_7)` with `s_1 s_i = [x, y]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def e7Words : List (List (GroupWord 6 × GroupWord 6)) :=
  [[([(1, false), (2, false), (0, false), (1, false), (2, false), (1, true)], [(1, false), (2, true), (3, false), (1, true), (2, false), (1, false), (5, false), (2, false), (0, false), (3, false), (0, true)])], [([(1, true), (2, true), (1, false), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true), (4, true), (5, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true), (0, true), (4, true), (3, true), (2, true), (1, true), (5, true), (4, true), (3, true), (2, true), (1, true), (0, true), (2, true), (3, true), (4, true), (5, true)], [(2, true), (5, false), (5, false), (2, true), (1, true), (5, false), (5, false), (3, true), (2, false), (0, true), (2, false), (4, false)])], [([(1, true), (2, true), (1, true), (0, true), (3, true), (2, true), (1, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (4, true), (5, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true), (0, true), (4, true), (3, true), (2, true)], [(5, false), (4, false), (5, true), (1, true), (0, false), (1, false), (3, true), (2, false), (5, false), (4, false), (5, false), (1, true)])], [([(0, false), (1, false), (2, false), (3, false), (4, false), (0, false), (2, false), (0, false), (1, true)], [(4, false), (2, true), (1, false), (3, true), (4, false), (2, true), (4, true), (0, true), (3, true), (1, false), (2, false), (2, false)])], [([(2, true), (1, true), (0, true), (2, true), (1, true), (3, true), (2, true), (0, true), (4, true), (3, true), (2, true), (1, false), (5, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true)], [(5, false), (4, false), (2, true), (4, false), (2, false), (4, false), (0, true), (5, false), (4, false), (1, true), (4, true), (5, true)])], [([(5, false), (4, false), (0, false), (2, false), (1, false), (3, false), (2, false), (0, false), (1, true), (2, false), (3, false), (4, false), (5, false), (4, false), (3, false), (2, false), (0, false), (1, true), (2, false), (3, false), (4, false), (2, false), (0, false), (1, false), (2, false), (0, false), (1, true)], [(5, false), (2, true), (2, true), (3, false), (1, true), (4, false), (4, false), (4, false), (3, true), (2, true), (0, true), (0, true)])]]

/-- The image of the simple reflection `s_1` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s0 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 89010710832726081253079331660979927910738139348250157015067863088717757154310675761140542669472743466480479445232145984916397180312137125086278194576990777010225176562798877952564394841370768717077430002616577803182473157871405501418403216316646113033621335412408918647741328208830231309749687695145693479216804940987171889492608935744626218074809108212854393974940056278651068056524262837493532140916271246367766135725981457272311498170396228816391478719580541791010684269227076953191659608079716015082453032750201259386088963480829474875328986997461247292300729895429060296960
    89010710832726081253079331660979927910738139348250157015067863088717757154310675761140542669472743466480479445232145984916397180312137125086278194576990777010225176562798877952564394841370768717077430002616577803182473157871405501418403216316646113033621335412408918647741328208830231309749687695145693479216804940987171889492608935744626218074809108212854393974940056278651068056524262837493532140916271246367766135725981457272311498170396228816391478719580541791010684269227076953191659608079716015082453032750201259386088963480829474875328986997461247292300729895429060296960
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The image of the simple reflection `s_2` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s1 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 89010710832725745160573664327011865655001534195172156572029841823658207043231101043802628421921106830820596304422421317916365731339148311099118156091552032768052749800936893722238863459242903602066052674649311454638870308919610737695631439850121415556421755401047893425885406630231936187911698949312903457021608009322224789828904352407647578748832712751322788583890075032190668581173632455960337638476507605507091754517361869844024683750491297439236307071527961790087919949776068437252672927273739175231361404614268020690124539330156985917535811968215798081600529533688539644160
    89010710832725745160573664327011865655001534195172156572029841823658207043231101043802628421921106830820596304422421317916365731339148311099118156091552032768052749800936893722238863459242903602066052674649311454638870308919610737695631439850121415556421755401047893425885406630231936187911698949312903457021608009322224789828904352407647578748832712751322788583890075032190668581173632455960337638476507605507091754517361869844024683750491297439236307071527961790087919949776068437252672927273739175231361404614268020690124539330156985917535811968215798081600529533688539644160
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The image of the simple reflection `s_3` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s2 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 89010710832725402503963370627364295535526243015298607720203138388088637365769298447309234922099636652628348390238353580383200998594676370555720707503927908793706236790573201821053711182041563541460687449652229342570526387967529471056195326576030969474378205385490726534178970814684624007031138469673240435877308467731969823307603428626509971949246185419030926345789057091119817046957404686416414072966610646446665143868118977979809090438877435855977447406062237351592367730610043421384504111996747352804511589093607623756986762479872381024853535629217352854616913376959090786560
    89010710832725402503963370627364295535526243015298607720203138388088637365769298447309234922099636652628348390238353580383200998594676370555720707503927908793706236790573201821053711182041563541460687449652229342570526387967529471056195326576030969474378205385490726534178970814684624007031138469673240435877308467731969823307603428626509971949246185419030926345789057091119817046957404686416414072966610646446665143868118977979809090438877435855977447406062237351592367730610043421384504111996747352804511589093607623756986762479872381024853535629217352854616913376959090786560
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The image of the simple reflection `s_4` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s3 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 89010710832640042910130877206708003749349610260806860228615476707521639412999621624136243410890099550295999371546899742044953127578143394138412304511063266077750055471037771434985094932733828567853417974424534737440391081970025492170683333504004647549303129551017993181816534318053234969632442459471171472322958958151580610157650206769295376867532388729443024778298343187551267650437572991721555535106833475772311902737852580937802243341788334158493689947287813248816311912124689756212793079699244884313142787429127544085793965507334345058105239667088144767415794074021729009920
    89010710832640042910130877206708003749349610260806860228615476707521639412999621624136243410890099550295999371546899742044953127578143394138412304511063266077750055471037771434985094932733828567853417974424534737440391081970025492170683333504004647549303129551017993181816534318053234969632442459471171472322958958151580610157650206769295376867532388729443024778298343187551267650437572991721555535106833475772311902737852580937802243341788334158493689947287813248816311912124689756212793079699244884313142787429127544085793965507334345058105239667088144767415794074021729009920
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The image of the simple reflection `s_5` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s4 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 89010710810700264150582695879341347570602379639193712775311131494705267005467256417672972516130707027641272670499857506364556314413365910106844130183277556654555157157589973286414576495382358348751340812622970834430037622382482898841242477459535875755081285688992938906838564085580194674000720177745601772980687998638192790563005220109659726726096972908414256933601375281297676028713014200539248185622909514389545026221822017710258168673419390244577778195333212451218536174944495415726537171977727659927722687435799347653039636826786080386538862230650927073065225153698198585600
    89010710810700264150582695879341347570602379639193712775311131494705267005467256417672972516130707027641272670499857506364556314413365910106844130183277556654555157157589973286414576495382358348751340812622970834430037622382482898841242477459535875755081285688992938906838564085580194674000720177745601772980687998638192790563005220109659726726096972908414256933601375281297676028713014200539248185622909514389545026221822017710258168673419390244577778195333212451218536174944495415726537171977727659927722687435799347653039636826786080386538862230650927073065225153698198585600
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The image of the simple reflection `s_6` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s5 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 89010705194116901706207898348262833316819273222936357638137612170049419181808009805050148501756882014052811331868236070135401196245721363126294025469182652191077678989204395424166771381287815872375665624230612170707887155723865931688857599765374110372060327379378632921180469949338753556681027974751023340537017912577617346810884890083431405196500266192333241786478468938406008034669488873095504086529266017540266949264646554445209593797113997554972443126216674526925600934368198225887169356792230052083239119209669790118298797121935275144589933084693701284667506412769201291520
    89010705194116901706207898348262833316819273222936357638137612170049419181808009805050148501756882014052811331868236070135401196245721363126294025469182652191077678989204395424166771381287815872375665624230612170707887155723865931688857599765374110372060327379378632921180469949338753556681027974751023340537017912577617346810884890083431405196500266192333241786478468938406008034669488873095504086529266017540266949264646554445209593797113997554972443126216674526925600934368198225887169356792230052083239119209669790118298797121935275144589933084693701284667506412769201291520
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The image of the simple reflection `s_7` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s6 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 89009267348776115946259729774853842860623865006537613671896692136821199477515671748239901582709068039123905188079288616485677621204664182690799205419704713969298316402361291377463631387307842123824816506314272786097356710457216781231765426096882799816157991450823156657925662942594748014929599516353403847839256678298476699410071340026712495865272731902373716457151706519977115725415149880507933000779461637045803973724935878245619137459719909472973709217714650128263931385754393887714013311822530463451046604827324751380106489031479666528040008012852142582034974872094430528000
    89009267348776115946259729774853842860623865006537613671896692136821199477515671748239901582709068039123905188079288616485677621204664182690799205419704713969298316402361291377463631387307842123824816506314272786097356710457216781231765426096882799816157991450823156657925662942594748014929599516353403847839256678298476699410071340026712495865272731902373716457151706519977115725415149880507933000779461637045803973724935878245619137459719909472973709217714650128263931385754393887714013311822530463451046604827324751380106489031479666528040008012852142582034974872094430528000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The image of the simple reflection `s_8` of `W(E_8)` as a permutation of the `240` cosets of a maximal parabolic subgroup, stored eight bits per point. -/
def e8s7 : Equiv.Perm (Fin 240) :=
  PermCodes.ofCode 240 88641178941534961399528574982138238545009766446908023463409241110158317936682356471617633603174630474096410721676928762109057451723967480760488752786115614103825220803087670216954915848673154407946683689811272789384193844601854938040247186807725488887106964406024991535107448763231100192255586321037215524907197107539801416774221345695381422475744379110681344642604809461168923280172265326295488071939935737768634204425527249392605223905464488185283470819312050649868202355840080816383269232997040547004719210216720483947879020412282081345680059604537367862608213191634035277825
    88641178941534961399528574982138238545009766446908023463409241110158317936682356471617633603174630474096410721676928762109057451723967480760488752786115614103825220803087670216954915848673154407946683689811272789384193844601854938040247186807725488887106964406024991535107448763231100192255586321037215524907197107539801416774221345695381422475744379110681344642604809461168923280172265326295488071939935737768634204425527249392605223905464488185283470819312050649868202355840080816383269232997040547004719210216720483947879020412282081345680059604537367862608213191634035277825
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The images of the simple reflections of `W(E_8)`. -/
def e8 : Fin 8 → Equiv.Perm (Fin 240) := ![e8s0, e8s1, e8s2, e8s3, e8s4, e8s5, e8s6, e8s7]

/-- Words `x, y` in the generators `s_1 s_2, …, s_1 s_8` of the rotation subgroup of `W(E_8)` with `s_1 s_i = [x, y]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def e8Words : List (List (GroupWord 7 × GroupWord 7)) :=
  [[([(2, false), (1, false), (3, false), (2, false), (1, false), (0, false), (2, false), (3, false), (4, false), (5, false), (4, false), (3, false), (2, false), (1, false), (6, false), (0, false), (2, false), (3, false), (4, false), (5, false), (1, false), (2, false), (3, false), (4, false), (0, false), (2, false), (1, false), (3, false), (2, false), (0, false), (1, true), (2, false), (3, false), (4, false), (5, false), (6, false), (3, false), (0, false), (2, false), (0, false), (1, false), (0, false), (0, false), (2, true), (3, true), (4, true), (1, true), (2, true), (3, true), (0, true), (2, true), (1, false), (3, false), (0, false), (2, false), (0, false), (5, false), (0, false), (1, false), (0, false), (2, false), (0, false), (3, false), (4, false), (5, true), (3, true), (2, true), (1, true), (0, true), (2, true), (3, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, false)], [(6, true), (2, true), (4, true), (6, false), (1, false), (4, false), (2, true), (4, true), (2, true), (6, true), (4, false), (0, false)])], [([(4, false), (5, false), (3, false), (4, false), (2, false), (1, false), (3, false), (2, false), (0, false), (1, true), (2, false), (3, false), (4, false), (5, false), (6, false), (5, true), (4, true), (2, true), (3, true), (0, true), (2, true), (1, false), (0, false), (2, false), (1, false), (3, false), (2, false), (4, false), (3, false), (5, false), (4, false), (5, false)], [(6, false), (5, true), (6, false), (6, false), (5, false), (3, true), (2, false), (1, true), (6, true), (5, false), (5, false), (6, false)])], [([(3, false), (4, false), (5, false), (6, false), (2, true), (1, false), (2, false), (1, true), (3, false), (2, false), (4, false), (3, false), (5, false), (4, false), (2, false), (1, true), (3, false), (2, false), (0, false), (3, false), (0, false), (1, true)], [(1, false), (6, true), (1, true), (3, false), (1, false), (3, false), (1, true), (4, true), (2, false), (5, false), (1, false)])], [([(4, false), (5, false), (6, false), (3, false), (4, false), (2, false), (1, false), (3, false), (2, false), (1, false), (0, false), (2, false), (3, false), (4, false), (5, false), (4, false), (3, false), (2, false), (1, false), (6, false), (0, false), (2, false), (3, false), (4, false), (5, false), (1, false), (2, false), (3, false), (4, false), (0, false), (2, false), (1, false), (3, false), (2, false), (0, false), (1, true), (2, false), (3, false), (4, false), (5, false), (6, false), (0, false), (4, false), (3, false), (2, false), (1, false), (0, false), (2, false), (0, false), (1, true), (2, false), (3, false), (5, false), (4, false), (0, false), (2, false), (0, false), (1, true), (3, false), (2, false)], [(1, true), (5, false), (4, false), (2, false), (4, false), (2, false), (6, false), (2, true), (6, false), (1, false), (5, true), (3, false)])], [([(3, true), (0, true), (2, true), (1, true), (0, true), (2, true), (3, true), (0, true), (2, true), (1, true), (0, true), (2, true), (4, true), (5, true), (3, true), (2, true), (1, false), (0, true), (2, true), (0, true), (1, true), (2, false), (0, false), (3, false), (2, false), (1, false), (4, false), (3, false), (2, false), (0, true), (0, true), (1, true), (0, true), (2, true), (0, true), (3, true), (0, true), (5, true), (0, true), (4, true), (0, true), (3, true), (0, true), (2, true), (0, true), (1, true), (0, true), (5, true), (0, true), (2, true), (0, true), (3, true), (0, true), (4, true), (6, true), (5, true), (4, true), (3, true), (2, true), (1, false), (0, true), (2, true), (3, true), (1, true), (2, true), (0, true), (4, true), (3, true), (2, true), (1, true), (5, true), (4, true), (3, true), (2, true), (0, true), (6, true), (1, true), (2, true), (3, true), (4, true), (5, true), (4, true), (3, true), (2, true), (0, true), (1, true), (2, true), (3, true), (1, true), (2, true), (0, true), (4, true), (3, true), (2, true), (1, true), (6, true), (5, true), (4, true), (3, true), (2, true), (0, true), (1, true), (2, true), (3, true), (4, true), (5, true)], [(3, true), (1, false), (3, true), (5, true), (6, true), (3, true), (2, false), (2, false), (6, false), (0, true), (5, false), (4, false)])], [([(1, false), (0, true), (2, true), (3, true), (2, true), (1, true), (0, true), (2, true), (1, false), (0, true), (4, true), (3, true), (2, true), (1, true), (0, true), (2, true), (1, true), (2, false), (0, false), (3, false), (2, false), (1, true), (4, false), (3, false), (2, false), (0, true), (1, true), (6, true), (5, true), (4, true)], [(1, false), (0, true), (5, true), (0, true), (4, true), (1, true), (2, false), (0, true), (3, false), (1, true), (2, true), (4, true)])], [([(1, false), (0, false), (2, false), (3, false), (4, false), (5, false), (6, false), (1, false), (2, false), (3, false), (4, false), (0, false), (2, false), (1, false), (3, false), (2, false), (1, false), (0, false), (2, false), (3, false), (4, false), (5, false), (4, false), (3, false), (2, false), (1, false), (6, false), (0, false), (2, false), (3, false), (4, false), (5, false), (1, false), (2, false), (3, false), (4, false), (0, false), (2, false), (1, false), (3, false), (2, false), (0, false), (1, true), (2, false), (3, false), (4, false), (5, false), (6, false), (0, false), (2, false), (0, false), (3, false), (0, false), (1, false), (0, false), (2, false), (0, false), (0, false), (1, false), (0, false), (2, false), (0, false), (3, false), (0, false), (4, false), (0, false), (5, false), (0, false), (3, false), (0, false), (2, false), (0, false), (1, false), (0, false), (0, false), (2, true), (3, true), (4, true), (1, true), (2, true), (3, true), (0, true), (2, true), (1, false), (4, false), (0, false), (2, false), (3, false), (4, true), (5, true), (2, true), (1, true), (0, true), (2, true), (3, true), (4, true), (0, false), (1, true), (2, false), (3, false), (2, false), (0, false), (1, false), (2, false), (0, false), (5, false), (0, false), (3, false), (0, false), (1, true)], [(1, false), (4, true), (2, false), (5, true), (3, false), (1, false), (4, true), (2, false), (6, true), (5, true), (3, false), (3, false)])]]

/-- The image of the simple reflection `s_1` of `W(F_4)` as a permutation of the `24` cosets of a maximal parabolic subgroup, in one-line notation. -/
def f4s0 : Equiv.Perm (Fin 24) where
  toFun := ![0, 1, 2, 4, 3, 6, 5, 9, 8, 7, 10, 11, 12, 13, 14, 17, 18, 15, 16, 20, 19, 21, 22, 23]
  invFun := ![0, 1, 2, 4, 3, 6, 5, 9, 8, 7, 10, 11, 12, 13, 14, 17, 18, 15, 16, 20, 19, 21, 22, 23]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_2` of `W(F_4)` as a permutation of the `24` cosets of a maximal parabolic subgroup, in one-line notation. -/
def f4s1 : Equiv.Perm (Fin 24) where
  toFun := ![0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 15, 16, 13, 14, 17, 18, 19, 21, 20, 22, 23]
  invFun := ![0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 15, 16, 13, 14, 17, 18, 19, 21, 20, 22, 23]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_3` of `W(F_4)` as a permutation of the `24` cosets of a maximal parabolic subgroup, in one-line notation. -/
def f4s2 : Equiv.Perm (Fin 24) where
  toFun := ![0, 2, 1, 5, 6, 3, 4, 7, 10, 9, 8, 13, 14, 11, 12, 15, 19, 17, 20, 16, 18, 22, 21, 23]
  invFun := ![0, 2, 1, 5, 6, 3, 4, 7, 10, 9, 8, 13, 14, 11, 12, 15, 19, 17, 20, 16, 18, 22, 21, 23]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_4` of `W(F_4)` as a permutation of the `24` cosets of a maximal parabolic subgroup, in one-line notation. -/
def f4s3 : Equiv.Perm (Fin 24) where
  toFun := ![1, 0, 2, 3, 4, 7, 9, 5, 11, 6, 12, 8, 10, 14, 13, 16, 15, 18, 17, 19, 20, 21, 23, 22]
  invFun := ![1, 0, 2, 3, 4, 7, 9, 5, 11, 6, 12, 8, 10, 14, 13, 16, 15, 18, 17, 19, 20, 21, 23, 22]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The images of the simple reflections of `W(F_4)`. -/
def f4 : Fin 4 → Equiv.Perm (Fin 24) := ![f4s0, f4s1, f4s2, f4s3]

/-- The image of the simple reflection `s_1` of `W(G_2)` as a permutation of the `6` cosets of a maximal parabolic subgroup, in one-line notation. -/
def g2s0 : Equiv.Perm (Fin 6) where
  toFun := ![0, 2, 1, 4, 3, 5]
  invFun := ![0, 2, 1, 4, 3, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_2` of `W(G_2)` as a permutation of the `6` cosets of a maximal parabolic subgroup, in one-line notation. -/
def g2s1 : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 3, 2, 5, 4]
  invFun := ![1, 0, 3, 2, 5, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The images of the simple reflections of `W(G_2)`. -/
def g2 : Fin 2 → Equiv.Perm (Fin 6) := ![g2s0, g2s1]

/-- The image of the simple reflection `s_1` of `W(H_3)` as a permutation of the `12` cosets of a maximal parabolic subgroup, in one-line notation. -/
def h3s0 : Equiv.Perm (Fin 12) where
  toFun := ![1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 11, 10]
  invFun := ![1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 11, 10]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_2` of `W(H_3)` as a permutation of the `12` cosets of a maximal parabolic subgroup, in one-line notation. -/
def h3s1 : Equiv.Perm (Fin 12) where
  toFun := ![0, 2, 1, 4, 3, 5, 6, 8, 7, 10, 9, 11]
  invFun := ![0, 2, 1, 4, 3, 5, 6, 8, 7, 10, 9, 11]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The image of the simple reflection `s_3` of `W(H_3)` as a permutation of the `12` cosets of a maximal parabolic subgroup, in one-line notation. -/
def h3s2 : Equiv.Perm (Fin 12) where
  toFun := ![0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]
  invFun := ![0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The images of the simple reflections of `W(H_3)`. -/
def h3 : Fin 3 → Equiv.Perm (Fin 12) := ![h3s0, h3s1, h3s2]

/-- Words `x, y` in the generators `s_1 s_2, …, s_1 s_3` of the rotation subgroup of `W(H_3)` with `s_1 s_i = [x, y]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def h3Words : List (List (GroupWord 2 × GroupWord 2)) :=
  [[([(1, true), (0, false)], [(1, true), (1, true), (1, true), (0, false), (1, true), (0, true), (1, true), (0, true), (1, false), (0, true), (0, true)])], [([(1, true), (0, true), (1, true), (0, true), (0, true), (1, false), (0, true), (0, true)], [(1, true), (0, true), (1, true), (0, false), (0, false), (1, false), (0, false), (1, false), (1, false), (0, false), (0, false), (0, false)])]]

set_option maxRecDepth 10000 in
/-- The image of the simple reflection `s_1` of `W(H_4)` as a permutation of the `120` cosets of a maximal parabolic subgroup, in one-line notation. -/
def h4s0 : Equiv.Perm (Fin 120) where
  toFun := ![1, 0, 2, 3, 4, 5, 8, 7, 6, 10, 9, 12, 11, 15, 14, 13, 18, 17, 16, 22, 20, 25, 19, 26, 24, 21, 23, 29, 28, 27, 32, 35, 30, 38, 37, 31, 40, 34, 33, 42, 36, 44, 39, 46, 41, 48, 43, 51, 45, 53, 50, 47, 52, 49, 57, 55, 56, 54, 62, 59, 60, 66, 58, 63, 68, 65, 61, 67, 64, 72, 70, 75, 69, 76, 79, 71, 73, 82, 81, 74, 84, 78, 77, 86, 80, 88, 83, 90, 85, 91, 87, 89, 95, 93, 94, 92, 98, 97, 96, 102, 100, 105, 99, 106, 104, 101, 103, 108, 107, 110, 109, 113, 112, 111, 114, 115, 116, 117, 119, 118]
  invFun := ![1, 0, 2, 3, 4, 5, 8, 7, 6, 10, 9, 12, 11, 15, 14, 13, 18, 17, 16, 22, 20, 25, 19, 26, 24, 21, 23, 29, 28, 27, 32, 35, 30, 38, 37, 31, 40, 34, 33, 42, 36, 44, 39, 46, 41, 48, 43, 51, 45, 53, 50, 47, 52, 49, 57, 55, 56, 54, 62, 59, 60, 66, 58, 63, 68, 65, 61, 67, 64, 72, 70, 75, 69, 76, 79, 71, 73, 82, 81, 74, 84, 78, 77, 86, 80, 88, 83, 90, 85, 91, 87, 89, 95, 93, 94, 92, 98, 97, 96, 102, 100, 105, 99, 106, 104, 101, 103, 108, 107, 110, 109, 113, 112, 111, 114, 115, 116, 117, 119, 118]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxRecDepth 10000 in
/-- The image of the simple reflection `s_2` of `W(H_4)` as a permutation of the `120` cosets of a maximal parabolic subgroup, in one-line notation. -/
def h4s1 : Equiv.Perm (Fin 120) where
  toFun := ![0, 2, 1, 3, 4, 6, 5, 9, 8, 7, 10, 11, 14, 13, 12, 17, 19, 15, 21, 16, 23, 18, 25, 20, 27, 22, 26, 24, 31, 29, 33, 28, 36, 30, 39, 35, 32, 41, 40, 34, 38, 37, 44, 43, 42, 45, 50, 47, 52, 49, 46, 55, 48, 56, 58, 51, 53, 61, 54, 59, 64, 57, 66, 63, 60, 69, 62, 71, 68, 65, 74, 67, 72, 77, 70, 75, 80, 73, 83, 79, 76, 85, 84, 78, 82, 81, 88, 87, 86, 89, 93, 94, 92, 90, 91, 97, 99, 95, 101, 96, 103, 98, 105, 100, 107, 102, 106, 104, 108, 109, 112, 111, 110, 114, 113, 115, 116, 118, 117, 119]
  invFun := ![0, 2, 1, 3, 4, 6, 5, 9, 8, 7, 10, 11, 14, 13, 12, 17, 19, 15, 21, 16, 23, 18, 25, 20, 27, 22, 26, 24, 31, 29, 33, 28, 36, 30, 39, 35, 32, 41, 40, 34, 38, 37, 44, 43, 42, 45, 50, 47, 52, 49, 46, 55, 48, 56, 58, 51, 53, 61, 54, 59, 64, 57, 66, 63, 60, 69, 62, 71, 68, 65, 74, 67, 72, 77, 70, 75, 80, 73, 83, 79, 76, 85, 84, 78, 82, 81, 88, 87, 86, 89, 93, 94, 92, 90, 91, 97, 99, 95, 101, 96, 103, 98, 105, 100, 107, 102, 106, 104, 108, 109, 112, 111, 110, 114, 113, 115, 116, 118, 117, 119]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxRecDepth 10000 in
/-- The image of the simple reflection `s_3` of `W(H_4)` as a permutation of the `120` cosets of a maximal parabolic subgroup, in one-line notation. -/
def h4s2 : Equiv.Perm (Fin 120) where
  toFun := ![0, 1, 3, 2, 5, 4, 6, 7, 8, 11, 12, 9, 10, 16, 14, 18, 13, 20, 15, 19, 17, 23, 22, 21, 28, 26, 25, 30, 24, 32, 27, 33, 29, 31, 34, 38, 36, 37, 35, 43, 40, 45, 46, 39, 48, 41, 42, 47, 44, 54, 52, 51, 50, 57, 49, 59, 60, 53, 58, 55, 56, 64, 62, 67, 61, 70, 68, 63, 66, 73, 65, 71, 76, 69, 77, 75, 72, 74, 78, 82, 80, 81, 79, 87, 84, 89, 90, 83, 91, 85, 86, 88, 96, 94, 93, 98, 92, 100, 95, 99, 97, 103, 102, 101, 104, 106, 105, 109, 110, 107, 108, 111, 112, 113, 115, 114, 117, 116, 118, 119]
  invFun := ![0, 1, 3, 2, 5, 4, 6, 7, 8, 11, 12, 9, 10, 16, 14, 18, 13, 20, 15, 19, 17, 23, 22, 21, 28, 26, 25, 30, 24, 32, 27, 33, 29, 31, 34, 38, 36, 37, 35, 43, 40, 45, 46, 39, 48, 41, 42, 47, 44, 54, 52, 51, 50, 57, 49, 59, 60, 53, 58, 55, 56, 64, 62, 67, 61, 70, 68, 63, 66, 73, 65, 71, 76, 69, 77, 75, 72, 74, 78, 82, 80, 81, 79, 87, 84, 89, 90, 83, 91, 85, 86, 88, 96, 94, 93, 98, 92, 100, 95, 99, 97, 103, 102, 101, 104, 106, 105, 109, 110, 107, 108, 111, 112, 113, 115, 114, 117, 116, 118, 119]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxRecDepth 10000 in
/-- The image of the simple reflection `s_4` of `W(H_4)` as a permutation of the `120` cosets of a maximal parabolic subgroup, in one-line notation. -/
def h4s3 : Equiv.Perm (Fin 120) where
  toFun := ![0, 1, 2, 4, 3, 7, 9, 5, 10, 6, 8, 13, 15, 11, 17, 12, 16, 14, 18, 19, 24, 21, 22, 27, 20, 25, 29, 23, 28, 26, 34, 31, 37, 39, 30, 35, 41, 32, 42, 33, 44, 36, 38, 47, 40, 49, 51, 43, 53, 45, 55, 46, 56, 48, 54, 50, 52, 57, 58, 63, 65, 61, 62, 59, 69, 60, 66, 70, 72, 64, 67, 74, 68, 78, 71, 79, 81, 83, 73, 75, 85, 76, 86, 77, 88, 80, 82, 87, 84, 92, 90, 95, 89, 93, 97, 91, 96, 94, 98, 99, 104, 101, 102, 107, 100, 105, 108, 103, 106, 111, 113, 109, 114, 110, 112, 116, 115, 117, 118, 119]
  invFun := ![0, 1, 2, 4, 3, 7, 9, 5, 10, 6, 8, 13, 15, 11, 17, 12, 16, 14, 18, 19, 24, 21, 22, 27, 20, 25, 29, 23, 28, 26, 34, 31, 37, 39, 30, 35, 41, 32, 42, 33, 44, 36, 38, 47, 40, 49, 51, 43, 53, 45, 55, 46, 56, 48, 54, 50, 52, 57, 58, 63, 65, 61, 62, 59, 69, 60, 66, 70, 72, 64, 67, 74, 68, 78, 71, 79, 81, 83, 73, 75, 85, 76, 86, 77, 88, 80, 82, 87, 84, 92, 90, 95, 89, 93, 97, 91, 96, 94, 98, 99, 104, 101, 102, 107, 100, 105, 108, 103, 106, 111, 113, 109, 114, 110, 112, 116, 115, 117, 118, 119]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The images of the simple reflections of `W(H_4)`. -/
def h4 : Fin 4 → Equiv.Perm (Fin 120) := ![h4s0, h4s1, h4s2, h4s3]

/-- Words `x, y` in the generators `s_1 s_2, …, s_1 s_4` of the rotation subgroup of `W(H_4)` with `s_1 s_i = [x, y]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def h4Words : List (List (GroupWord 3 × GroupWord 3)) :=
  [[([(2, true), (0, true), (1, true), (2, true), (1, true), (2, false)], [(1, false), (2, true), (1, true), (0, false), (1, false), (0, true), (1, false), (1, false), (2, false), (0, false), (0, false), (2, false)])], [([(0, false), (1, false)], [(1, true), (0, true), (1, true), (0, true), (0, true), (2, true), (0, true), (2, false), (2, false), (0, false), (2, false)])], [([(2, true), (1, true), (2, true), (0, true), (1, true), (2, true), (0, false), (1, true)], [(2, true), (0, true), (0, true), (2, false), (1, true), (0, false), (1, true), (2, true), (1, false), (2, true), (1, false), (0, true)])]]

end Catalogue.Properties.CoxeterGroupsData
