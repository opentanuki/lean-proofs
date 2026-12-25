import OpenTanuki.RepresentationTheory.ClassCover

/-! The class representatives of the Coxeter group `W(E_6)`, the codes of its faithful permutation
representation, and the chunks of the conjugation trees of its classes, for the certificate of its
complex characters in `Catalogue.Properties.Characters.CoxeterGroupE6`. -/

namespace Catalogue.CoxeterGroupE6.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- The class representatives `s_{a_1} ⋯ s_{a_l}`, given by the words `a_1 ⋯ a_l` of the
simple reflections, numbered from `0`. -/
def words : Fin 25 → List (Fin 6) :=
  ![[], [4, 1, 0], [5, 4, 2, 0], [5, 4, 3, 2, 0], [0], [5, 4, 2, 1, 0], [2, 0],
    [4, 3, 2, 1, 3, 4, 3, 2, 1, 3, 2, 1], [5, 4, 3, 2, 1, 3, 4, 3, 2, 1, 3, 2, 1, 0], [4, 3, 2, 1],
    [5, 4, 3, 2, 1, 3, 4, 5, 4, 3, 0, 2, 1, 3, 4, 3, 0, 2, 1, 3, 0, 2, 1, 0],
    [4, 5, 3, 4, 3, 2, 1, 3, 0, 2, 1, 0], [3, 4, 1, 3, 2, 1], [5, 4, 3, 2, 1, 0], [4, 3, 2, 1, 0],
    [2, 1, 0], [1, 0], [3, 2, 0], [4, 2, 1, 0], [4, 3, 2, 1, 3, 4, 3, 2, 1, 3, 2, 1, 0],
    [3, 4, 1, 3, 2, 1, 0], [4, 3, 1, 0], [3, 2, 1, 0], [5, 3, 2, 1, 0], [5, 3, 4, 1, 3, 2, 1, 0]]

/-- The sizes of the conjugacy classes of the representatives. -/
def sizes : Fin 25 → ℕ := ![1, 540, 480, 4320, 36, 1440, 240, 45, 1440, 1440, 80, 720, 540, 4320, 6480, 1440, 270, 1620,
    2160, 540, 4320, 3240, 5184, 5184, 5760]

/-- The codes of the permutations of the simple reflections on the `27` points, with `5`-bit
fields, the points of their inverses, and the base points whose images separate the elements. -/
def cfg : Config where
  b := 5
  r := 6
  gc := [36485634807213324333512053110361383077889, 36485594522665017416607373157327669692448, 36485547956825004418442926899855045526592, 36484347156846365743251111654484728679456, 36444428778679493316028744955184151693344, 35167040674730269974627101036004983801888]
  gp := [[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 11, 10, 15, 14, 13, 17, 16, 19, 18, 21, 20, 22, 23, 24, 25, 26], [0, 1, 2, 4, 3, 6, 5, 9, 8, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 18, 19, 23, 22, 24, 25, 26], [0, 2, 1, 3, 4, 5, 6, 7, 10, 9, 8, 13, 12, 11, 16, 15, 14, 17, 18, 22, 20, 23, 19, 21, 24, 25, 26], [0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 13, 14, 15, 18, 19, 16, 17, 20, 21, 22, 24, 23, 25, 26], [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 14, 12, 16, 11, 17, 13, 15, 18, 19, 20, 21, 22, 23, 25, 24, 26], [0, 1, 2, 3, 4, 7, 9, 5, 11, 6, 13, 8, 15, 10, 14, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 25]]
  bp := [0, 1, 2, 3, 5]
  w := 25

/-- The codes of the permutations of the class representatives. -/
noncomputable def roots (c : Fin 25) : ℕ := cfg.wordCode 27 (words c)

end Catalogue.CoxeterGroupE6.CharacterCertificate
