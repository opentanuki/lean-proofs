import OpenTanuki.Combinatorics.GroupScheme
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Tests.FiniteReps.S3
import Tests.FiniteReps.D4
import Tests.FiniteReps.Q8
import Tests.FiniteReps.A4
import Tests.FiniteReps.S4
import Tests.FiniteReps.A5

/-! Association schemes. The Hamming schemes `H(2, 3)` and `H(3, 2)` are checked as schemes on the
words, their intersection numbers are those of the catalogue's Bose–Mesner algebras, so that the
two structure tensors agree, and the Krawtchouk matrix of the catalogue's Fourier transform is
their first eigenmatrix, with multiplicities `C(n, j) (q - 1)^j`. The thin scheme of the symmetric
group of degree 3, whose relations are the group elements, is not commutative, and neither is its
Bose–Mesner algebra. The conjugacy class schemes of the dihedral groups of orders 6 and 8, the
quaternion group, the alternating groups of degrees 4 and 5, and the symmetric group of degree 4
have the central character values computed by GAP as first eigenmatrix, with the squared degrees
of the representations of `Tests.FiniteReps` as multiplicities. -/

namespace OpenTanuki.Tests.AssociationSchemes

noncomputable section

open Combinatorics RepresentationTheory GroupTheory FieldTheory

/-- The array of a list of rows of coordinate lists. -/
def matOf {a b : ℕ} (rows : List (List (List ℤ))) : Fin a → Fin b → List ℤ :=
  fun i j => (rows.getD i.val []).getD j.val []

/-- The Hamming distance of the base-`q` digit vectors of length `n` of two numbers. -/
def hammingDist (n q x y : ℕ) : ℕ :=
  ((List.range n).filter fun i => (x / q ^ i) % q != (y / q ^ i) % q).length

/-- The Hamming relation on the words of length `n` over an alphabet of size `q`. -/
def hammingRel (n q : ℕ) (x y : Fin (q ^ n)) : Fin (n + 1) :=
  ⟨min (hammingDist n q x y) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

namespace H23

theorem scheme_check : AssocScheme.checkScheme (hammingRel 2 3) = true := by decide +kernel

/-- The Hamming scheme `H(2, 3)`. -/
abbrev scheme : AssocScheme 9 := AssocScheme.ofCheck scheme_check

/-- The structure tensor of the Bose–Mesner algebra is the catalogue's. -/
theorem tensor_eq : scheme.tensor ℚ = Catalogue.HammingSchemeBoseMesnerAlgebras.tensor 2 3 ℚ := by
  have h : ∀ i j k : Fin (scheme.d + 1), scheme.intersectionNumber i j k =
      Catalogue.HammingSchemeBoseMesnerAlgebras.intersectionNumber 2 3 i j k := by decide +kernel
  funext i j k
  simp only [AssocScheme.tensor, Catalogue.HammingSchemeBoseMesnerAlgebras.tensor, h]

/-- The Krawtchouk matrix of the catalogue's Fourier transform, rows `j` and columns `i`. -/
def krawtchouk : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun j i => (Catalogue.HammingSchemeBoseMesnerAlgebras.krawtchouk 2 3 i j : ℚ)

def eigenmatrix : AssocScheme.EigenmatrixCert ℚ 3 :=
  ⟨⟨krawtchouk, (1 / 9 : ℚ) • krawtchouk⟩, scheme.intersectionNumber⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

/-- The Krawtchouk matrix is the first eigenmatrix. -/
theorem isEigenmatrix : scheme.IsEigenmatrix krawtchouk :=
  AssocScheme.EigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are `C(2, j) 2^j`. -/
theorem multiplicity_eq : ∀ j : Fin 3, scheme.multiplicity krawtchouk j = ((Nat.choose 2 j * 2 ^ (j : ℕ) : ℕ) : ℚ) := by
  intro j
  rw [show krawtchouk = eigenmatrix.linear.forward from rfl,
    AssocScheme.EigenmatrixCert.multiplicity_eq eigenmatrix_check]
  revert j
  decide +kernel

/-- The Bose–Mesner algebra is commutative. -/
theorem isCommutative : Catalogue.Properties.IsCommutative (scheme.BoseMesner ℚ) :=
  (scheme.isCommutative_boseMesner_iff ℚ).mpr isEigenmatrix.isCommutative

end H23

namespace H32

theorem scheme_check : AssocScheme.checkScheme (hammingRel 3 2) = true := by decide +kernel

/-- The Hamming scheme `H(3, 2)`, the scheme of the cube. -/
abbrev scheme : AssocScheme 8 := AssocScheme.ofCheck scheme_check

/-- The structure tensor of the Bose–Mesner algebra is the catalogue's. -/
theorem tensor_eq : scheme.tensor ℚ = Catalogue.HammingSchemeBoseMesnerAlgebras.tensor 3 2 ℚ := by
  have h : ∀ i j k : Fin (scheme.d + 1), scheme.intersectionNumber i j k =
      Catalogue.HammingSchemeBoseMesnerAlgebras.intersectionNumber 3 2 i j k := by decide +kernel
  funext i j k
  simp only [AssocScheme.tensor, Catalogue.HammingSchemeBoseMesnerAlgebras.tensor, h]

/-- The Krawtchouk matrix of the catalogue's Fourier transform, rows `j` and columns `i`. -/
def krawtchouk : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun j i => (Catalogue.HammingSchemeBoseMesnerAlgebras.krawtchouk 3 2 i j : ℚ)

def eigenmatrix : AssocScheme.EigenmatrixCert ℚ 4 :=
  ⟨⟨krawtchouk, (1 / 8 : ℚ) • krawtchouk⟩, scheme.intersectionNumber⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

/-- The Krawtchouk matrix is the first eigenmatrix. -/
theorem isEigenmatrix : scheme.IsEigenmatrix krawtchouk :=
  AssocScheme.EigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are `C(3, j)`. -/
theorem multiplicity_eq : ∀ j : Fin 4, scheme.multiplicity krawtchouk j = (Nat.choose 3 j : ℚ) := by
  intro j
  rw [show krawtchouk = eigenmatrix.linear.forward from rfl,
    AssocScheme.EigenmatrixCert.multiplicity_eq eigenmatrix_check]
  revert j
  decide +kernel

end H32

namespace ThinS3

/-- The thin scheme of the symmetric group of degree 3: the relation of `(x, y)` is `x⁻¹ y`. -/
def rel (x y : Fin 6) : Fin 6 :=
  FiniteReps.S3.e ((FiniteReps.S3.e.symm x)⁻¹ * FiniteReps.S3.e.symm y)

theorem scheme_check : AssocScheme.checkScheme (d := 5) rel = true := by decide +kernel

abbrev scheme : AssocScheme 6 := AssocScheme.ofCheck scheme_check

/-- The thin scheme of a nonabelian group is not commutative. -/
theorem not_isCommutative : ¬ scheme.IsCommutative := by decide +kernel

/-- Its Bose–Mesner algebra is not commutative. -/
theorem not_isCommutative_boseMesner :
    ¬ Catalogue.Properties.IsCommutative (scheme.BoseMesner ℚ) := by
  rw [scheme.isCommutative_boseMesner_iff ℚ]
  exact not_isCommutative

end ThinS3

namespace S3

open FiniteReps.S3 in
theorem one_class : classes.classOf (e 1) = 0 := by decide +kernel

/-- The conjugacy class scheme. -/
abbrev scheme := groupScheme FiniteReps.S3.e FiniteReps.S3.classes FiniteReps.S3.classes_check one_class

/-- The central character eigenmatrix computed by GAP, with the second eigenmatrix and the class
multiplication coefficients. -/
def eigenmatrix : CycEigenmatrixCert 6 3 :=
  ⟨matOf [[[1], [2], [3]], [[1], [2], [-3]], [[1], [-1], []]],
   matOf [[[1], [1], [4]], [[1], [1], [-2]], [[1], [-1], []]],
   fun i j k => (([[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[0, 1, 0], [2, 1, 0], [0, 0, 2]], [[0, 0, 1], [0, 0, 2], [3, 3, 0]]].getD i.val []).getD j.val []).getD k.val 0⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 6 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are the squared degrees. -/
theorem multiplicity_eq (j : Fin 3) :
    scheme.multiplicity (cycMatrix 6 eigenmatrix.first) j =
      ((FiniteReps.S3.family j).toRepCert.dim : CycModel 6) ^ 2 := by
  have h : ∀ j : Fin 3, CycFast.beq 6 (eigenmatrix.second 0 j)
      [((FiniteReps.S3.family j).dim ^ 2 : ℕ)] = true := by decide +kernel
  rw [CycEigenmatrixCert.multiplicity_eq eigenmatrix_check, CycFast.ofInts_eq_of_beq (h j),
    CycFast.ofInts_singleton, Int.cast_natCast, Nat.cast_pow]
  rfl

end S3

namespace D4

open FiniteReps.D4 in
theorem one_class : classes.classOf (e 1) = 0 := by decide +kernel

/-- The conjugacy class scheme. -/
abbrev scheme := groupScheme FiniteReps.D4.e FiniteReps.D4.classes FiniteReps.D4.classes_check one_class

/-- The central character eigenmatrix computed by GAP, with the second eigenmatrix and the class
multiplication coefficients. -/
def eigenmatrix : CycEigenmatrixCert 4 5 :=
  ⟨matOf [[[1], [2], [1], [2], [2]], [[1], [2], [1], [-2], [-2]], [[1], [-2], [1], [2], [-2]], [[1], [-2], [1], [-2], [2]], [[1], [], [-1], [], []]],
   matOf [[[1], [1], [1], [1], [4]], [[1], [1], [-1], [-1], []], [[1], [1], [1], [1], [-4]], [[1], [-1], [1], [-1], []], [[1], [-1], [-1], [1], []]],
   fun i j k => (([[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [[0, 1, 0, 0, 0], [2, 0, 2, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 2], [0, 0, 0, 2, 0]], [[0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [[0, 0, 0, 1, 0], [0, 0, 0, 0, 2], [0, 0, 0, 1, 0], [2, 0, 2, 0, 0], [0, 2, 0, 0, 0]], [[0, 0, 0, 0, 1], [0, 0, 0, 2, 0], [0, 0, 0, 0, 1], [0, 2, 0, 0, 0], [2, 0, 2, 0, 0]]].getD i.val []).getD j.val []).getD k.val 0⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 4 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are the squared degrees. -/
theorem multiplicity_eq (j : Fin 5) :
    scheme.multiplicity (cycMatrix 4 eigenmatrix.first) j =
      ((FiniteReps.D4.family j).toRepCert.dim : CycModel 4) ^ 2 := by
  have h : ∀ j : Fin 5, CycFast.beq 4 (eigenmatrix.second 0 j)
      [((FiniteReps.D4.family j).dim ^ 2 : ℕ)] = true := by decide +kernel
  rw [CycEigenmatrixCert.multiplicity_eq eigenmatrix_check, CycFast.ofInts_eq_of_beq (h j),
    CycFast.ofInts_singleton, Int.cast_natCast, Nat.cast_pow]
  rfl

end D4

namespace Q8

open FiniteReps.Q8 in
theorem one_class : classes.classOf (e 1) = 0 := by decide +kernel

/-- The conjugacy class scheme. -/
abbrev scheme := groupScheme FiniteReps.Q8.e FiniteReps.Q8.classes FiniteReps.Q8.classes_check one_class

/-- The central character eigenmatrix computed by GAP, with the second eigenmatrix and the class
multiplication coefficients. -/
def eigenmatrix : CycEigenmatrixCert 4 5 :=
  ⟨matOf [[[1], [2], [1], [2], [2]], [[1], [2], [1], [-2], [-2]], [[1], [-2], [1], [2], [-2]], [[1], [-2], [1], [-2], [2]], [[1], [], [-1], [], []]],
   matOf [[[1], [1], [1], [1], [4]], [[1], [1], [-1], [-1], []], [[1], [1], [1], [1], [-4]], [[1], [-1], [1], [-1], []], [[1], [-1], [-1], [1], []]],
   fun i j k => (([[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [[0, 1, 0, 0, 0], [2, 0, 2, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 2], [0, 0, 0, 2, 0]], [[0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [[0, 0, 0, 1, 0], [0, 0, 0, 0, 2], [0, 0, 0, 1, 0], [2, 0, 2, 0, 0], [0, 2, 0, 0, 0]], [[0, 0, 0, 0, 1], [0, 0, 0, 2, 0], [0, 0, 0, 0, 1], [0, 2, 0, 0, 0], [2, 0, 2, 0, 0]]].getD i.val []).getD j.val []).getD k.val 0⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 4 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are the squared degrees. -/
theorem multiplicity_eq (j : Fin 5) :
    scheme.multiplicity (cycMatrix 4 eigenmatrix.first) j =
      ((FiniteReps.Q8.family j).toRepCert.dim : CycModel 4) ^ 2 := by
  have h : ∀ j : Fin 5, CycFast.beq 4 (eigenmatrix.second 0 j)
      [((FiniteReps.Q8.family j).dim ^ 2 : ℕ)] = true := by decide +kernel
  rw [CycEigenmatrixCert.multiplicity_eq eigenmatrix_check, CycFast.ofInts_eq_of_beq (h j),
    CycFast.ofInts_singleton, Int.cast_natCast, Nat.cast_pow]
  rfl

end Q8

namespace A4

open FiniteReps.A4 in
theorem one_class : classes.classOf (e 1) = 0 := by decide +kernel

/-- The conjugacy class scheme. -/
abbrev scheme := groupScheme FiniteReps.A4.e FiniteReps.A4.classes FiniteReps.A4.classes_check one_class

/-- The central character eigenmatrix computed by GAP, with the second eigenmatrix and the class
multiplication coefficients. -/
def eigenmatrix : CycEigenmatrixCert 6 4 :=
  ⟨matOf [[[1], [4], [4], [3]], [[1], [-4, 4], [0, -4], [3]], [[1], [0, -4], [-4, 4], [3]], [[1], [], [], [-1]]],
   matOf [[[1], [1], [1], [9]], [[1], [0, -1], [-1, 1], []], [[1], [-1, 1], [0, -1], []], [[1], [1], [1], [-3]]],
   fun i j k => (([[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[0, 1, 0, 0], [0, 0, 4, 0], [4, 0, 0, 4], [0, 3, 0, 0]], [[0, 0, 1, 0], [4, 0, 0, 4], [0, 4, 0, 0], [0, 0, 3, 0]], [[0, 0, 0, 1], [0, 3, 0, 0], [0, 0, 3, 0], [3, 0, 0, 2]]].getD i.val []).getD j.val []).getD k.val 0⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 6 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are the squared degrees. -/
theorem multiplicity_eq (j : Fin 4) :
    scheme.multiplicity (cycMatrix 6 eigenmatrix.first) j =
      ((FiniteReps.A4.family j).toRepCert.dim : CycModel 6) ^ 2 := by
  have h : ∀ j : Fin 4, CycFast.beq 6 (eigenmatrix.second 0 j)
      [((FiniteReps.A4.family j).dim ^ 2 : ℕ)] = true := by decide +kernel
  rw [CycEigenmatrixCert.multiplicity_eq eigenmatrix_check, CycFast.ofInts_eq_of_beq (h j),
    CycFast.ofInts_singleton, Int.cast_natCast, Nat.cast_pow]
  rfl

end A4

namespace S4

open FiniteReps.S4 in
theorem one_class : classes.classOf (e 1) = 0 := by decide +kernel

/-- The conjugacy class scheme. -/
abbrev scheme := groupScheme FiniteReps.S4.e FiniteReps.S4.classes FiniteReps.S4.classes_check one_class

/-- The central character eigenmatrix computed by GAP, with the second eigenmatrix and the class
multiplication coefficients. -/
def eigenmatrix : CycEigenmatrixCert 12 5 :=
  ⟨matOf [[[1], [6], [8], [3], [6]], [[1], [-6], [8], [3], [-6]], [[1], [], [-4], [3], []], [[1], [2], [], [-1], [-2]], [[1], [-2], [], [-1], [2]]],
   matOf [[[1], [1], [4], [9], [9]], [[1], [-1], [], [3], [-3]], [[1], [1], [-2], [], []], [[1], [1], [4], [-3], [-3]], [[1], [-1], [], [-3], [3]]],
   fun i j k => (([[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [[0, 1, 0, 0, 0], [6, 0, 3, 2, 0], [0, 4, 0, 0, 4], [0, 1, 0, 0, 2], [0, 0, 3, 4, 0]], [[0, 0, 1, 0, 0], [0, 4, 0, 0, 4], [8, 0, 4, 8, 0], [0, 0, 3, 0, 0], [0, 4, 0, 0, 4]], [[0, 0, 0, 1, 0], [0, 1, 0, 0, 2], [0, 0, 3, 0, 0], [3, 0, 0, 2, 0], [0, 2, 0, 0, 1]], [[0, 0, 0, 0, 1], [0, 0, 3, 4, 0], [0, 4, 0, 0, 4], [0, 2, 0, 0, 1], [6, 0, 3, 2, 0]]].getD i.val []).getD j.val []).getD k.val 0⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 12 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are the squared degrees. -/
theorem multiplicity_eq (j : Fin 5) :
    scheme.multiplicity (cycMatrix 12 eigenmatrix.first) j =
      ((FiniteReps.S4.family j).toRepCert.dim : CycModel 12) ^ 2 := by
  have h : ∀ j : Fin 5, CycFast.beq 12 (eigenmatrix.second 0 j)
      [((FiniteReps.S4.family j).dim ^ 2 : ℕ)] = true := by decide +kernel
  rw [CycEigenmatrixCert.multiplicity_eq eigenmatrix_check, CycFast.ofInts_eq_of_beq (h j),
    CycFast.ofInts_singleton, Int.cast_natCast, Nat.cast_pow]
  rfl

end S4

namespace A5

open FiniteReps.A5 in
theorem one_class : classes.classOf (e 1) = 0 := by decide +kernel

/-- The conjugacy class scheme. -/
abbrev scheme := groupScheme FiniteReps.A5.e FiniteReps.A5.classes FiniteReps.A5.classes_check one_class

/-- The central character eigenmatrix computed by GAP, with the second eigenmatrix and the class
multiplication coefficients. -/
def eigenmatrix : CycEigenmatrixCert 60 5 :=
  ⟨matOf [[[1], [20], [15], [12], [12]], [[1], [], [-5], [4, 0, 0, 0, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, -4]], [[1], [], [-5], [0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, -4], [4, 0, 0, 0, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 4]], [[1], [5], [], [-3], [-3]], [[1], [-4], [3], [], []]],
   matOf [[[1], [9], [9], [16], [25]], [[1], [], [], [4], [-5]], [[1], [-3], [-3], [], [5]], [[1], [3, 0, 0, 0, -3, 0, -3, 0, 0, 0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, -3], [-4], []], [[1], [0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, -3], [3, 0, 0, 0, -3, 0, -3, 0, 0, 0, 0, 0, 0, 0, 3], [-4], []]],
   fun i j k => (([[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [[0, 1, 0, 0, 0], [20, 7, 8, 5, 5], [0, 6, 4, 5, 5], [0, 3, 4, 5, 5], [0, 3, 4, 5, 5]], [[0, 0, 1, 0, 0], [0, 6, 4, 5, 5], [15, 3, 2, 5, 5], [0, 3, 4, 0, 5], [0, 3, 4, 5, 0]], [[0, 0, 0, 1, 0], [0, 3, 4, 5, 5], [0, 3, 4, 0, 5], [12, 3, 0, 5, 1], [0, 3, 4, 1, 1]], [[0, 0, 0, 0, 1], [0, 3, 4, 5, 5], [0, 3, 4, 5, 0], [0, 3, 4, 1, 1], [12, 3, 0, 1, 5]]].getD i.val []).getD j.val []).getD k.val 0⟩

theorem eigenmatrix_check : eigenmatrix.check scheme = true := by decide +kernel

theorem isEigenmatrix : scheme.IsEigenmatrix (cycMatrix 60 eigenmatrix.first) :=
  CycEigenmatrixCert.isEigenmatrix eigenmatrix_check

/-- The multiplicities are the squared degrees. -/
theorem multiplicity_eq (j : Fin 5) :
    scheme.multiplicity (cycMatrix 60 eigenmatrix.first) j =
      ((![1, 3, 3, 4, 5] j : ℕ) : CycModel 60) ^ 2 := by
  have h : ∀ j : Fin 5, CycFast.beq 60 (eigenmatrix.second 0 j)
      [((![1, 3, 3, 4, 5] j : ℕ) ^ 2 : ℕ)] = true := by decide +kernel
  rw [CycEigenmatrixCert.multiplicity_eq eigenmatrix_check, CycFast.ofInts_eq_of_beq (h j),
    CycFast.ofInts_singleton, Int.cast_natCast, Nat.cast_pow]

end A5

end

end OpenTanuki.Tests.AssociationSchemes
