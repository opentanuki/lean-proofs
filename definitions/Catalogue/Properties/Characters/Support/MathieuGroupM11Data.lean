import OpenTanuki.RepresentationTheory.ClassCover

/-! The class representatives of the Mathieu group `M_11`, the codes of its standard generators on
the `11` points, and the chunks of the conjugation trees of its classes, for the certificate of its
complex characters in `Catalogue.Properties.Characters.MathieuGroupM11`. -/

namespace Catalogue.MathieuGroupM11.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- The class representatives, given by words in the standard generators `a` (`0`) and `b`
(`1`). -/
def words : Fin 10 → List (Fin 2) :=
  ![[], [0], [1, 1, 0, 1, 1, 0], [1, 1, 0], [1], [1, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 1, 0, 1, 1, 0, 1, 0], [1, 0, 1, 0], [1, 0], [1, 1, 1, 0, 1, 1, 0, 1, 0]]

/-- The sizes of the conjugacy classes of the representatives. -/
def sizes : Fin 10 → ℕ := ![1, 165, 440, 1320, 990, 990, 990, 720, 720, 1584]

/-- The codes of the standard generators on the `11` points, with `4`-bit fields, the points of
their inverses, and the base points whose images separate the elements. -/
def cfg : Config where
  b := 4
  r := 2
  gc := [3399539401360, 11617995925315]
  gp := [[0, 9, 2, 10, 6, 5, 4, 8, 7, 1, 3], [7, 8, 3, 0, 1, 4, 6, 2, 5, 9, 10]]
  bp := [0, 1, 2, 3]
  w := 16

/-- The codes of the permutations of the class representatives. -/
noncomputable def roots (c : Fin 10) : ℕ := cfg.wordCode 11 (words c)

end Catalogue.MathieuGroupM11.CharacterCertificate
