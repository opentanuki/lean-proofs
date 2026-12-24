import Tests.QuasigroupCharacters

/-! The character table of Johnson and Smith of the Cayley-Dickson loop `Q_3` of order 16. -/

namespace OpenTanuki.Tests.QuasigroupCharacters

noncomputable section

open Combinatorics Structures RepresentationTheory FieldTheory

namespace Q3

/-! The Cayley-Dickson loop `Q_3` of order 16. -/

/-- The operation table of the catalogue's Cayley-Dickson loop. -/
def t : OpTable 16 := OpTable.ofMagma (Catalogue.CayleyDicksonLoops.indexEquiv 3)

theorem t_latin : t.checkLatin = true := by decide +kernel

instance : Quasigroup t.Carrier := OpTable.quasigroup t t_latin

/-- The orbital certificate: labels of pairs, representatives, and paths to them. -/
def cert : Quasigroup.OrbitalCert 16 8 where
  lab := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6, 1, 8, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5, 2, 3, 8, 1, 6, 7, 4, 5], ![3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 8, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3], ![5, 4, 7, 6, 1, 0, 3, 2, 5, 4, 7, 6, 1, 8, 3, 2], ![6, 7, 4, 5, 2, 3, 0, 1, 6, 7, 4, 5, 2, 3, 8, 1], ![7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 8], ![8, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7], ![1, 8, 3, 2, 5, 4, 7, 6, 1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 8, 1, 6, 7, 4, 5, 2, 3, 0, 1, 6, 7, 4, 5], ![3, 2, 1, 8, 7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 7, 6, 1, 8, 3, 2, 5, 4, 7, 6, 1, 0, 3, 2], ![6, 7, 4, 5, 2, 3, 8, 1, 6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 5, 4, 3, 2, 1, 8, 7, 6, 5, 4, 3, 2, 1, 0]]
  rep := ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8)]
  step := ![![none, none, none, none, none, none, none, none, none, some (false, 10), some (false, 9), some (false, 9), some (false, 9), some (false, 9), some (false, 9), some (false, 9)], ![some (false, 3), some (true, 1), some (false, 1), some (true, 1), some (false, 1), some (true, 1), some (true, 1), some (false, 1), some (true, 1), some (true, 1), some (true, 1), some (false, 1), some (true, 1), some (false, 1), some (false, 1), some (true, 1)], ![some (false, 11), some (true, 2), some (true, 2), some (false, 2), some (false, 2), some (false, 2), some (true, 2), some (true, 2), some (true, 2), some (false, 2), some (true, 2), some (true, 2), some (true, 2), some (true, 2), some (false, 2), some (false, 2)], ![some (false, 2), some (false, 3), some (true, 3), some (true, 3), some (false, 3), some (true, 3), some (false, 3), some (true, 3), some (true, 3), some (true, 3), some (false, 3), some (true, 3), some (true, 3), some (false, 3), some (true, 3), some (false, 3)], ![some (false, 13), some (true, 4), some (true, 4), some (true, 4), some (true, 4), some (false, 4), some (false, 4), some (false, 4), some (true, 4), some (false, 4), some (false, 4), some (false, 4), some (true, 4), some (true, 4), some (true, 4), some (true, 4)], ![some (false, 4), some (false, 5), some (true, 5), some (false, 5), some (true, 5), some (true, 5), some (true, 5), some (false, 5), some (true, 5), some (true, 5), some (false, 5), some (true, 5), some (false, 5), some (true, 5), some (false, 5), some (true, 5)], ![some (false, 7), some (false, 6), some (false, 6), some (true, 6), some (true, 6), some (false, 6), some (true, 6), some (true, 6), some (true, 6), some (true, 6), some (true, 6), some (false, 6), some (false, 6), some (true, 6), some (true, 6), some (false, 6)], ![some (false, 14), some (true, 7), some (false, 7), some (false, 7), some (true, 7), some (true, 7), some (false, 7), some (true, 7), some (true, 7), some (false, 7), some (true, 7), some (true, 7), some (false, 7), some (false, 7), some (true, 7), some (true, 7)], ![some (true, 8), some (false, 2), some (false, 1), some (false, 1), some (false, 1), some (false, 1), some (false, 1), some (false, 1), some (true, 8), some (true, 8), some (true, 8), some (true, 8), some (true, 8), some (true, 8), some (true, 8), some (true, 8)], ![some (true, 9), some (true, 9), some (true, 9), some (false, 9), some (true, 9), some (false, 9), some (false, 9), some (true, 9), some (false, 11), some (true, 9), some (false, 9), some (true, 9), some (false, 9), some (true, 9), some (true, 9), some (false, 9)], ![some (true, 10), some (false, 10), some (true, 10), some (true, 10), some (true, 10), some (true, 10), some (false, 10), some (false, 10), some (false, 3), some (true, 10), some (true, 10), some (false, 10), some (false, 10), some (false, 10), some (true, 10), some (true, 10)], ![some (true, 11), some (true, 11), some (false, 11), some (true, 11), some (true, 11), some (false, 11), some (true, 11), some (false, 11), some (false, 10), some (false, 11), some (true, 11), some (true, 11), some (false, 11), some (true, 11), some (false, 11), some (true, 11)], ![some (true, 12), some (false, 12), some (false, 12), some (false, 12), some (true, 12), some (true, 12), some (true, 12), some (true, 12), some (false, 5), some (true, 12), some (true, 12), some (true, 12), some (true, 12), some (false, 12), some (false, 12), some (false, 12)], ![some (true, 13), some (true, 13), some (false, 13), some (true, 13), some (false, 13), some (true, 13), some (false, 13), some (true, 13), some (false, 12), some (false, 13), some (true, 13), some (false, 13), some (true, 13), some (true, 13), some (true, 13), some (false, 13)], ![some (true, 14), some (true, 14), some (true, 14), some (false, 14), some (false, 14), some (true, 14), some (true, 14), some (false, 14), some (false, 15), some (false, 14), some (false, 14), some (true, 14), some (true, 14), some (false, 14), some (true, 14), some (true, 14)], ![some (true, 15), some (false, 15), some (true, 15), some (true, 15), some (false, 15), some (false, 15), some (true, 15), some (true, 15), some (false, 6), some (true, 15), some (false, 15), some (false, 15), some (true, 15), some (true, 15), some (false, 15), some (true, 15)]]
  depth := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2], ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1]]

theorem cert_check : cert.check t.carrierEquiv = true := by decide +kernel

/-- The scheme of the multiplication group on the loop. -/
abbrev scheme : AssocScheme 16 := Quasigroup.OrbitalCert.scheme t.carrierEquiv cert cert_check

/-- The multiplication group has 9 orbits on pairs, the number of quasigroup conjugacy classes
found by the Python script. -/
theorem card_classes : Nat.card (MulAction.orbitRel.Quotient (Quasigroup.multiplicationGroup t.Carrier)
    (t.Carrier × t.Carrier)) = 9 :=
  Quasigroup.card_orbits_pairs (Quasigroup.OrbitalCert.isOrbitalLabeling cert_check)
    (Quasigroup.OrbitalCert.exists_label_eq cert_check)

/-- The scheme is commutative. -/
theorem isCommutative : scheme.IsCommutative :=
  Quasigroup.quasigroupScheme_isCommutative (Quasigroup.OrbitalCert.isOrbitalLabeling cert_check)
    (Quasigroup.OrbitalCert.label_self cert_check) (Quasigroup.OrbitalCert.exists_label_eq cert_check)

/-- The valencies of the classes. -/
theorem valency_eq : ∀ i : Fin 9, scheme.valency i = ![1, 2, 2, 2, 2, 2, 2, 2, 1] i := by decide +kernel

/-- The first eigenmatrix, the second eigenmatrix, and the intersection numbers. -/
def eigenmatrix : CycEigenmatrixCert 8 9 :=
  ⟨![![[1], [2], [-2], [-2], [-2], [-2], [2], [2], [1]], ![[1], [-2], [2], [-2], [-2], [2], [-2], [2], [1]], ![[1], [-2], [-2], [2], [-2], [2], [2], [-2], [1]], ![[1], [2], [-2], [-2], [2], [2], [-2], [-2], [1]], ![[1], [], [], [], [], [], [], [], [-1]], ![[1], [-2], [-2], [2], [2], [-2], [-2], [2], [1]], ![[1], [-2], [2], [-2], [2], [-2], [2], [-2], [1]], ![[1], [2], [2], [2], [-2], [-2], [-2], [-2], [1]], ![[1], [2], [2], [2], [2], [2], [2], [2], [1]]],
   ![![[1], [1], [1], [1], [8], [1], [1], [1], [1]], ![[1], [-1], [-1], [1], [], [-1], [-1], [1], [1]], ![[-1], [1], [-1], [-1], [], [-1], [1], [1], [1]], ![[-1], [-1], [1], [-1], [], [1], [-1], [1], [1]], ![[-1], [-1], [-1], [1], [], [1], [1], [-1], [1]], ![[-1], [1], [1], [1], [], [-1], [-1], [-1], [1]], ![[1], [-1], [1], [-1], [], [-1], [1], [-1], [1]], ![[1], [1], [-1], [-1], [], [1], [-1], [-1], [1]], ![[1], [1], [1], [1], [-8], [1], [1], [1], [1]]],
   ![![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0]]]⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 8 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities of the characters. -/
theorem multiplicity_eq : ∀ j : Fin 9, eigenmatrix.second 0 j = ![[1], [1], [1], [1], [8], [1], [1], [1], [1]] j := by decide +kernel

/-- The degrees, the square roots of the multiplicities. -/
def degree : Fin 9 → List ℤ := ![[1], [1], [1], [1], [0, 2, 0, -2], [1], [1], [1], [1]]

/-- The character table of Johnson and Smith. -/
def charTable : Fin 9 → Fin 9 → List ℤ :=
  ![![[1], [1], [-1], [-1], [-1], [-1], [1], [1], [1]], ![[1], [-1], [1], [-1], [-1], [1], [-1], [1], [1]], ![[1], [-1], [-1], [1], [-1], [1], [1], [-1], [1]], ![[1], [1], [-1], [-1], [1], [1], [-1], [-1], [1]], ![[0, 2, 0, -2], [], [], [], [], [], [], [], [0, -2, 0, 2]], ![[1], [-1], [-1], [1], [1], [-1], [-1], [1], [1]], ![[1], [-1], [1], [-1], [1], [-1], [1], [-1], [1]], ![[1], [1], [1], [1], [-1], [-1], [-1], [-1], [1]], ![[1], [1], [1], [1], [1], [1], [1], [1], [1]]]

theorem charTable_check :
    Quasigroup.checkJSTable (m := 8) scheme eigenmatrix.first eigenmatrix.second degree charTable = true := by
  decide +kernel

/-- The degrees square to the multiplicities, and the character table of the eigenmatrix with these
degrees is the table above. -/
theorem jsCharacterTable_eq :
    (∀ j, CycModel.ofInts 8 (degree j) ^ 2 = scheme.multiplicity (cycMatrix 8 eigenmatrix.first) j) ∧
      ∀ j i, scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j))
        j i = CycModel.ofInts 8 (charTable j i) :=
  Quasigroup.jsCharacterTable_eq_of_check eigenmatrix_check charTable_check

/-- The row orthogonality of the character table. -/
theorem row_orthogonality (j l : Fin 9) :
    ∑ i, (scheme.valency i : CycModel 8) *
      scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) j i *
      scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) l
        (scheme.transpose i) = if j = l then (16 : CycModel 8) else 0 :=
  Quasigroup.jsCharacterTable_row_orthogonality isEigenmatrix jsCharacterTable_eq.1 j l

/-- The column orthogonality of the character table. -/
theorem column_orthogonality (i l : Fin 9) :
    ∑ j, scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) j i *
      scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) j
        (scheme.transpose l) = if i = l then (16 : CycModel 8) / scheme.valency i else 0 :=
  Quasigroup.jsCharacterTable_column_orthogonality isEigenmatrix jsCharacterTable_eq.1 i l

/-- The class of each element at the identity: `e_0`, `-e_0`, and the pairs `±e_i`. -/
theorem classOf_eq : ∀ y : Fin 16, scheme.rel 0 y = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7] y := by decide +kernel

end Q3

end

end OpenTanuki.Tests.QuasigroupCharacters
