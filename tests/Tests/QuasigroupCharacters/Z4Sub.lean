import Tests.QuasigroupCharacters

/-! The character table of Johnson and Smith of the integers modulo 4 under subtraction. -/

namespace OpenTanuki.Tests.QuasigroupCharacters

noncomputable section

open Combinatorics Structures RepresentationTheory FieldTheory

namespace Z4Sub

/-! The quasigroup of integers modulo 4 under subtraction, with three classes. -/

/-- The table of subtraction modulo 4. -/
def t : OpTable 4 := OpTable.ofFn fun x y => x - y

theorem t_latin : t.checkLatin = true := by decide +kernel

instance : Quasigroup t.Carrier := OpTable.quasigroup t t_latin

/-- The orbital certificate: labels of pairs, representatives, and paths to them. -/
def cert : Quasigroup.OrbitalCert 4 2 where
  lab := ![![0, 1, 2, 1], ![1, 0, 1, 2], ![2, 1, 0, 1], ![1, 2, 1, 0]]
  rep := ![(0, 0), (0, 1), (0, 2)]
  step := ![![none, none, none, some (true, 0)], ![some (true, 1), some (true, 1), some (false, 3), some (true, 1)], ![some (true, 2), some (true, 2), some (true, 2), some (false, 2)], ![some (false, 1), some (false, 1), some (true, 3), some (false, 1)]]
  depth := ![![0, 0, 0, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]

theorem cert_check : cert.check t.carrierEquiv = true := by decide +kernel

/-- The scheme of the multiplication group on the loop. -/
abbrev scheme : AssocScheme 4 := Quasigroup.OrbitalCert.scheme t.carrierEquiv cert cert_check

/-- The multiplication group has 3 orbits on pairs, the number of quasigroup conjugacy classes
found by the Python script. -/
theorem card_classes : Nat.card (MulAction.orbitRel.Quotient (Quasigroup.multiplicationGroup t.Carrier)
    (t.Carrier × t.Carrier)) = 3 :=
  Quasigroup.card_orbits_pairs (Quasigroup.OrbitalCert.isOrbitalLabeling cert_check)
    (Quasigroup.OrbitalCert.exists_label_eq cert_check)

/-- The scheme is commutative. -/
theorem isCommutative : scheme.IsCommutative :=
  Quasigroup.quasigroupScheme_isCommutative (Quasigroup.OrbitalCert.isOrbitalLabeling cert_check)
    (Quasigroup.OrbitalCert.label_self cert_check) (Quasigroup.OrbitalCert.exists_label_eq cert_check)

/-- The valencies of the classes. -/
theorem valency_eq : ∀ i : Fin 3, scheme.valency i = ![1, 2, 1] i := by decide +kernel

/-- The first eigenmatrix, the second eigenmatrix, and the intersection numbers. -/
def eigenmatrix : CycEigenmatrixCert 8 3 :=
  ⟨![![[1], [], [-1]], ![[1], [-2], [1]], ![[1], [2], [1]]],
   ![![[2], [1], [1]], ![[], [-1], [1]], ![[-2], [1], [1]]],
   ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![2, 0, 2], ![0, 1, 0]], ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]]⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 8 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities of the characters. -/
theorem multiplicity_eq : ∀ j : Fin 3, eigenmatrix.second 0 j = ![[2], [1], [1]] j := by decide +kernel

/-- The degrees, the square roots of the multiplicities. -/
def degree : Fin 3 → List ℤ := ![[0, 1, 0, -1], [1], [1]]

/-- The character table of Johnson and Smith. -/
def charTable : Fin 3 → Fin 3 → List ℤ :=
  ![![[0, 1, 0, -1], [], [0, -1, 0, 1]], ![[1], [-1], [1]], ![[1], [1], [1]]]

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
theorem row_orthogonality (j l : Fin 3) :
    ∑ i, (scheme.valency i : CycModel 8) *
      scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) j i *
      scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) l
        (scheme.transpose i) = if j = l then (4 : CycModel 8) else 0 :=
  Quasigroup.jsCharacterTable_row_orthogonality isEigenmatrix jsCharacterTable_eq.1 j l

/-- The column orthogonality of the character table. -/
theorem column_orthogonality (i l : Fin 3) :
    ∑ j, scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) j i *
      scheme.jsCharacterTable (cycMatrix 8 eigenmatrix.first) (fun j => CycModel.ofInts 8 (degree j)) j
        (scheme.transpose l) = if i = l then (4 : CycModel 8) / scheme.valency i else 0 :=
  Quasigroup.jsCharacterTable_column_orthogonality isEigenmatrix jsCharacterTable_eq.1 i l

end Z4Sub

end

end OpenTanuki.Tests.QuasigroupCharacters
