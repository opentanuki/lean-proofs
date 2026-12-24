import Catalogue.SchurAlgebras
import Catalogue.Properties.Support.GroupsDiagrams
import Catalogue.Properties.Support.UnprovedAlgebras

/-! The properties of the Schur algebras `S_F(n, r)` that the record O000263 asserts: for all `n`
and `r` and over every field, `S_F(n, r)` is associative (`isAssociative`) and unital
(`isUnital`), and over every field of characteristic `0` it is semisimple (`isSemisimple`), for the
ring structure `instRing`.

The first part, kept from the earlier work, checks associativity and unitality for
`(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]` by evaluation (`isAssociative_small`,
`isUnital_small`).

The general proof identifies the words in `I = {1, …, n}^r` with the maps `Fin r → Fin n`
(`toWord`). The matrix of the orbit of a pair of words lists the numbers `pairCount w w' a b` of
positions `t` with `w(t) = a` and `w'(t) = b` (`orbitMatrix_toWord`); the label of a pair is the index
of this matrix among the basis matrices (`lab`). Two pairs with the same matrix differ by a
permutation of the positions, since maps `Fin r → Fin n × Fin n` with the same fibers differ by a
permutation (`exists_perm_comp_eq`), and permuting the positions preserves every matrix
(`pairCount_comp`), so the labels are orbital (`isOrbitalLabeling`). The representative pair of a
basis matrix `A` lists each pair `(a, b)` exactly `A_ab` times, so its matrix is `A`
(`orbitMatrix_representative`), and the structure constants count paths of the labelling
(`countsPaths`). The theorems on orbital algebras of `Catalogue.Properties.Support.UnprovedAlgebras`
then give associativity, the identity `∑ ξ_A` over the diagonal matrices `A`, and, in
characteristic `0`, semisimplicity through the trace form of the matrices indexed by `I`. -/

namespace Catalogue.SchurAlgebras

open OpenTanuki Properties 

/-- Whether the basis element of index `a` of `S_F(n, r)` is `ξ_A` for a diagonal matrix `A`, the
orbit of a pair `(i, i)`; the sum of these basis elements is the identity. -/
def diagonalIndex (n r a : ℕ) : Bool :=
  let A := (SchurAlgebras.matrices n r).getD a []
  (List.range n).all fun i => (List.range n).all fun j => i == j || A.getD (n * i + j) 0 == 0

/-- The structure constants of `S_F(n, r)` for the small parameters
`(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]`, as a table: entry `c` of entry `b` of
row `a` is the coefficient of the basis element `c` in the product of the basis elements `a` and
`b`. -/
def table : ℕ → ℕ → List (List (List ℕ))
  | 1, 1 => [[[1]]]
  | 1, 2 => [[[1]]]
  | 1, 3 => [[[1]]]
  | 2, 1 => [[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0]],
      [[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]]
  | 2, 2 => [[[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]]
  | 3, 1 => [[[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1]]]
  | _, _ => []

/-- The entry `c` of entry `b` of row `a` of a table. -/
def entry (t : List (List (List ℕ))) (a b c : ℕ) : ℕ := ((t.getD a []).getD b []).getD c 0

/-- For the parameters `1` and `1`, the structure constants are those of `table 1 1`. -/
theorem structureConstant_table_1_1 : ∀ a < 1, ∀ b < 1, ∀ c < 1,
    structureConstant 1 1 a b c = entry (table 1 1) a b c := by
  decide +kernel

/-- For the parameters `1` and `1`, the table satisfies the equations of associativity. -/
theorem table_assoc_1_1 : ∀ i < 1, ∀ j < 1, ∀ k < 1, ∀ l < 1,
    ((List.range 1).map fun m => entry (table 1 1) i j m * entry (table 1 1) m k l).sum =
      ((List.range 1).map fun m => entry (table 1 1) j k m * entry (table 1 1) i m l).sum := by
  decide +kernel

/-- For the parameters `1` and `1`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_1_1 :
    (∀ j < 1, ∀ k < 1, ((List.range 1).map fun i =>
      if diagonalIndex 1 1 i then entry (table 1 1) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 1, ∀ k < 1, ((List.range 1).map fun i =>
      if diagonalIndex 1 1 i then entry (table 1 1) j i k else 0).sum = if j = k then 1 else 0 := by
  decide +kernel

/-- For the parameters `1` and `2`, the structure constants are those of `table 1 2`. -/
theorem structureConstant_table_1_2 : ∀ a < 1, ∀ b < 1, ∀ c < 1,
    structureConstant 1 2 a b c = entry (table 1 2) a b c := by
  decide +kernel

/-- For the parameters `1` and `2`, the table satisfies the equations of associativity. -/
theorem table_assoc_1_2 : ∀ i < 1, ∀ j < 1, ∀ k < 1, ∀ l < 1,
    ((List.range 1).map fun m => entry (table 1 2) i j m * entry (table 1 2) m k l).sum =
      ((List.range 1).map fun m => entry (table 1 2) j k m * entry (table 1 2) i m l).sum := by
  decide +kernel

/-- For the parameters `1` and `2`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_1_2 :
    (∀ j < 1, ∀ k < 1, ((List.range 1).map fun i =>
      if diagonalIndex 1 2 i then entry (table 1 2) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 1, ∀ k < 1, ((List.range 1).map fun i =>
      if diagonalIndex 1 2 i then entry (table 1 2) j i k else 0).sum = if j = k then 1 else 0 := by
  decide +kernel

/-- For the parameters `1` and `3`, the structure constants are those of `table 1 3`. -/
theorem structureConstant_table_1_3 : ∀ a < 1, ∀ b < 1, ∀ c < 1,
    structureConstant 1 3 a b c = entry (table 1 3) a b c := by
  decide +kernel

/-- For the parameters `1` and `3`, the table satisfies the equations of associativity. -/
theorem table_assoc_1_3 : ∀ i < 1, ∀ j < 1, ∀ k < 1, ∀ l < 1,
    ((List.range 1).map fun m => entry (table 1 3) i j m * entry (table 1 3) m k l).sum =
      ((List.range 1).map fun m => entry (table 1 3) j k m * entry (table 1 3) i m l).sum := by
  decide +kernel

/-- For the parameters `1` and `3`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_1_3 :
    (∀ j < 1, ∀ k < 1, ((List.range 1).map fun i =>
      if diagonalIndex 1 3 i then entry (table 1 3) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 1, ∀ k < 1, ((List.range 1).map fun i =>
      if diagonalIndex 1 3 i then entry (table 1 3) j i k else 0).sum = if j = k then 1 else 0 := by
  decide +kernel

/-- For the parameters `2` and `1`, the structure constants are those of `table 2 1`. -/
theorem structureConstant_table_2_1 : ∀ a < 4, ∀ b < 4, ∀ c < 4,
    structureConstant 2 1 a b c = entry (table 2 1) a b c := by
  decide +kernel

/-- For the parameters `2` and `1`, the table satisfies the equations of associativity. -/
theorem table_assoc_2_1 : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4,
    ((List.range 4).map fun m => entry (table 2 1) i j m * entry (table 2 1) m k l).sum =
      ((List.range 4).map fun m => entry (table 2 1) j k m * entry (table 2 1) i m l).sum := by
  decide +kernel

/-- For the parameters `2` and `1`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_2_1 :
    (∀ j < 4, ∀ k < 4, ((List.range 4).map fun i =>
      if diagonalIndex 2 1 i then entry (table 2 1) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 4, ∀ k < 4, ((List.range 4).map fun i =>
      if diagonalIndex 2 1 i then entry (table 2 1) j i k else 0).sum = if j = k then 1 else 0 := by
  decide +kernel

/-- For the parameters `2` and `2`, the structure constants are those of `table 2 2`. -/
theorem structureConstant_table_2_2 : ∀ a < 10, ∀ b < 10, ∀ c < 10,
    structureConstant 2 2 a b c = entry (table 2 2) a b c := by
  decide +kernel

/-- For the parameters `2` and `2`, the table satisfies the equations of associativity. -/
theorem table_assoc_2_2 : ∀ i < 10, ∀ j < 10, ∀ k < 10, ∀ l < 10,
    ((List.range 10).map fun m => entry (table 2 2) i j m * entry (table 2 2) m k l).sum =
      ((List.range 10).map fun m => entry (table 2 2) j k m * entry (table 2 2) i m l).sum := by
  decide +kernel

/-- For the parameters `2` and `2`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_2_2 :
    (∀ j < 10, ∀ k < 10, ((List.range 10).map fun i =>
      if diagonalIndex 2 2 i then entry (table 2 2) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 10, ∀ k < 10, ((List.range 10).map fun i =>
      if diagonalIndex 2 2 i then entry (table 2 2) j i k else 0).sum = if j = k then 1 else 0 := by
  decide +kernel

/-- For the parameters `3` and `1`, the structure constants are those of `table 3 1`. -/
theorem structureConstant_table_3_1 : ∀ a < 9, ∀ b < 9, ∀ c < 9,
    structureConstant 3 1 a b c = entry (table 3 1) a b c := by
  decide +kernel

/-- For the parameters `3` and `1`, the table satisfies the equations of associativity. -/
theorem table_assoc_3_1 : ∀ i < 9, ∀ j < 9, ∀ k < 9, ∀ l < 9,
    ((List.range 9).map fun m => entry (table 3 1) i j m * entry (table 3 1) m k l).sum =
      ((List.range 9).map fun m => entry (table 3 1) j k m * entry (table 3 1) i m l).sum := by
  decide +kernel

/-- For the parameters `3` and `1`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_3_1 :
    (∀ j < 9, ∀ k < 9, ((List.range 9).map fun i =>
      if diagonalIndex 3 1 i then entry (table 3 1) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 9, ∀ k < 9, ((List.range 9).map fun i =>
      if diagonalIndex 3 1 i then entry (table 3 1) j i k else 0).sum = if j = k then 1 else 0 := by
  decide +kernel

section Small

variable (F : Type*) [Field F]

/-- For the parameters `1` and `1`, `S_F(n, r)` is associative. -/
private theorem isAssociative_1_1 : IsAssociative (SchurAlgebras 1 1 F) := by
  have hd : (matrices 1 1).length = 1 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 1 1) (entry (table 1 1))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_1)
    (by rw [hd]; exact table_assoc_1_1)

/-- For the parameters `1` and `1`, `S_F(n, r)` is unital. -/
private theorem isUnital_1_1 : Properties.IsUnital (SchurAlgebras 1 1 F) := by
  have hd : (matrices 1 1).length = 1 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 1 1) (entry (table 1 1))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_1) (diagonalIndex 1 1)
    (by rw [hd]; exact table_unit_1_1.1) (by rw [hd]; exact table_unit_1_1.2)

/-- For the parameters `1` and `2`, `S_F(n, r)` is associative. -/
private theorem isAssociative_1_2 : IsAssociative (SchurAlgebras 1 2 F) := by
  have hd : (matrices 1 2).length = 1 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 1 2) (entry (table 1 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_2)
    (by rw [hd]; exact table_assoc_1_2)

/-- For the parameters `1` and `2`, `S_F(n, r)` is unital. -/
private theorem isUnital_1_2 : Properties.IsUnital (SchurAlgebras 1 2 F) := by
  have hd : (matrices 1 2).length = 1 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 1 2) (entry (table 1 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_2) (diagonalIndex 1 2)
    (by rw [hd]; exact table_unit_1_2.1) (by rw [hd]; exact table_unit_1_2.2)

/-- For the parameters `1` and `3`, `S_F(n, r)` is associative. -/
private theorem isAssociative_1_3 : IsAssociative (SchurAlgebras 1 3 F) := by
  have hd : (matrices 1 3).length = 1 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 1 3) (entry (table 1 3))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_3)
    (by rw [hd]; exact table_assoc_1_3)

/-- For the parameters `1` and `3`, `S_F(n, r)` is unital. -/
private theorem isUnital_1_3 : Properties.IsUnital (SchurAlgebras 1 3 F) := by
  have hd : (matrices 1 3).length = 1 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 1 3) (entry (table 1 3))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_3) (diagonalIndex 1 3)
    (by rw [hd]; exact table_unit_1_3.1) (by rw [hd]; exact table_unit_1_3.2)

/-- For the parameters `2` and `1`, `S_F(n, r)` is associative. -/
private theorem isAssociative_2_1 : IsAssociative (SchurAlgebras 2 1 F) := by
  have hd : (matrices 2 1).length = 4 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 2 1) (entry (table 2 1))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_2_1)
    (by rw [hd]; exact table_assoc_2_1)

/-- For the parameters `2` and `1`, `S_F(n, r)` is unital. -/
private theorem isUnital_2_1 : Properties.IsUnital (SchurAlgebras 2 1 F) := by
  have hd : (matrices 2 1).length = 4 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 2 1) (entry (table 2 1))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_2_1) (diagonalIndex 2 1)
    (by rw [hd]; exact table_unit_2_1.1) (by rw [hd]; exact table_unit_2_1.2)

/-- For the parameters `2` and `2`, `S_F(n, r)` is associative. -/
private theorem isAssociative_2_2 : IsAssociative (SchurAlgebras 2 2 F) := by
  have hd : (matrices 2 2).length = 10 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 2 2) (entry (table 2 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_2_2)
    (by rw [hd]; exact table_assoc_2_2)

/-- For the parameters `2` and `2`, `S_F(n, r)` is unital. -/
private theorem isUnital_2_2 : Properties.IsUnital (SchurAlgebras 2 2 F) := by
  have hd : (matrices 2 2).length = 10 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 2 2) (entry (table 2 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_2_2) (diagonalIndex 2 2)
    (by rw [hd]; exact table_unit_2_2.1) (by rw [hd]; exact table_unit_2_2.2)

/-- For the parameters `3` and `1`, `S_F(n, r)` is associative. -/
private theorem isAssociative_3_1 : IsAssociative (SchurAlgebras 3 1 F) := by
  have hd : (matrices 3 1).length = 9 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 3 1) (entry (table 3 1))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_3_1)
    (by rw [hd]; exact table_assoc_3_1)

/-- For the parameters `3` and `1`, `S_F(n, r)` is unital. -/
private theorem isUnital_3_1 : Properties.IsUnital (SchurAlgebras 3 1 F) := by
  have hd : (matrices 3 1).length = 9 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 3 1) (entry (table 3 1))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_3_1) (diagonalIndex 3 1)
    (by rw [hd]; exact table_unit_3_1.1) (by rw [hd]; exact table_unit_3_1.2)

end Small

/-- For `(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]` and every field `F`, the Schur
algebra `S_F(n, r)` is associative. -/
theorem isAssociative_small {n r : ℕ}
    (h : (n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]) (F : Type*) [Field F] :
    IsAssociative (SchurAlgebras n r F) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isAssociative_1_1 F
  · exact isAssociative_1_2 F
  · exact isAssociative_1_3 F
  · exact isAssociative_2_1 F
  · exact isAssociative_2_2 F
  · exact isAssociative_3_1 F

/-- For `(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]` and every field `F`, the Schur
algebra `S_F(n, r)` is unital. -/
theorem isUnital_small {n r : ℕ}
    (h : (n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]) (F : Type*) [Field F] :
    Properties.IsUnital (SchurAlgebras n r F) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isUnital_1_1 F
  · exact isUnital_1_2 F
  · exact isUnital_1_3 F
  · exact isUnital_2_1 F
  · exact isUnital_2_2 F
  · exact isUnital_3_1 F

/-! ### All `n` and `r` -/

section General

open Properties.UnprovedAlgebras Finset


/-! ### Lists of blocks -/

/-- Listing the values `f a b` for `a < m` and `b < n` row by row gives the values at
`(i / n, i % n)` for `i < mn`. -/
theorem flatMap_range_map {α : Type*} (m n : ℕ) (f : ℕ → ℕ → α) :
    (List.range m).flatMap (fun a => (List.range n).map (f a)) =
      (List.range (m * n)).map (fun i => f (i / n) (i % n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.mp hj
    have hn : 0 < n := by omega
    simp only [Function.comp_apply]
    rw [show m * n + j = j + m * n by omega, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The entry `(a, b)` of a list of `n × n` values listed row by row. -/
theorem getD_flatMap_range_map (n : ℕ) (f : ℕ → ℕ → ℕ) {a b : ℕ} (ha : a < n) (hb : b < n) :
    ((List.range n).flatMap fun a => (List.range n).map (f a)).getD (n * a + b) 0 = f a b := by
  have hn : 0 < n := by omega
  have hi : n * a + b < n * n := by nlinarith
  rw [flatMap_range_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [show n * a + b = b + a * n by ring, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- A list of length `n * n` is the list of its entries `(a, b)` row by row. -/
theorem eq_flatMap_range_map {n : ℕ} {A : List ℕ} (hA : A.length = n * n) :
    A = (List.range n).flatMap fun a => (List.range n).map fun b => A.getD (n * a + b) 0 := by
  rw [flatMap_range_map]
  apply List.ext_getElem
  · simp [hA]
  · intro i h₁ h₂
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at h₂
      · exact h
    simp only [List.getElem_map, List.getElem_range]
    rw [Nat.div_add_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]
    rfl

/-! ### Orbits of pairs of words -/

variable {n r : ℕ}

/-- The number of positions `k` at which `w(k) = a` and `w'(k) = b`. -/
def pairCount (w w' : Fin r → Fin n) (a b : ℕ) : ℕ :=
  (univ.filter fun k => (w k : ℕ) = a ∧ (w' k : ℕ) = b).card

/-- The matrix of the orbit of a pair of words of maps lists the numbers `pairCount`. -/
theorem orbitMatrix_toWord (w w' : Fin r → Fin n) :
    orbitMatrix n (toWord w) (toWord w') =
      (List.range n).flatMap fun a => (List.range n).map fun b => pairCount w w' a b := by
  unfold orbitMatrix
  refine List.flatMap_congr fun a _ => List.map_congr_left fun b _ => ?_
  have hz : List.zip (toWord w) (toWord w') = List.ofFn fun k => ((w k : ℕ), (w' k : ℕ)) := by
    apply List.ext_getElem
    · simp [toWord]
    · intro i h₁ h₂
      simp [toWord]
  rw [hz, length_filter_ofFn, pairCount]
  congr 1

/-- The numbers `pairCount w w' a b` over `a, b < n` add up to `r`. -/
theorem sum_pairCount (w w' : Fin r → Fin n) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, pairCount w w' a b = r := by
  have h1 : ∀ a, ∑ b ∈ Finset.range n, pairCount w w' a b =
      (univ.filter fun k => (w k : ℕ) = a).card := by
    intro a
    rw [Finset.card_eq_sum_card_fiberwise (f := fun k => (w' k : ℕ)) (t := Finset.range n)
      (fun k _ => Finset.mem_range.mpr (w' k).2)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pairCount, Finset.filter_filter]
  rw [Finset.sum_congr rfl fun a _ => h1 a,
    ← Finset.card_eq_sum_card_fiberwise (f := fun k => (w k : ℕ))
      (fun k _ => Finset.mem_range.mpr (w k).2)]
  simp

/-- A number `pairCount w w' a b` is at most the length `r`. -/
theorem pairCount_le (w w' : Fin r → Fin n) (a b : ℕ) : pairCount w w' a b ≤ r :=
  (card_filter_le _ _).trans (by simp)

/-- The matrix of the orbit of a pair of words is one of the matrices of the basis. -/
theorem orbitMatrix_mem (w w' : Fin r → Fin n) :
    orbitMatrix n (toWord w) (toWord w') ∈ matrices n r := by
  rw [matrices, List.mem_filter, mem_words, orbitMatrix_toWord]
  refine ⟨⟨by rw [flatMap_range_map]; simp, fun x hx => ?_⟩, ?_⟩
  · rw [flatMap_range_map] at hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact List.mem_range.mpr (Nat.lt_succ_of_le (pairCount_le _ _ _ _))
  · rw [beq_iff_eq, sum_flatMap_range]
    simp only [sum_map_range]
    exact sum_pairCount w w'

/-- The matrices of the basis are listed once each. -/
theorem nodup_matrices : (matrices n r).Nodup :=
  (nodup_words List.nodup_range _).filter _

/-- The label of a pair of maps: the index of the matrix of the orbit of their words. -/
def lab (w w' : Fin r → Fin n) : Fin (matrices n r).length :=
  ⟨(matrices n r).idxOf (orbitMatrix n (toWord w) (toWord w')),
    List.idxOf_lt_length_of_mem (orbitMatrix_mem w w')⟩

/-- A pair of maps has the label `c` exactly when the matrix of its orbit is the matrix of index
`c`. -/
theorem lab_eq_iff {w w' : Fin r → Fin n} {c : Fin (matrices n r).length} :
    lab w w' = c ↔ orbitMatrix n (toWord w) (toWord w') = (matrices n r)[(c : ℕ)] := by
  constructor
  · rintro rfl
    exact (List.getElem_idxOf _).symm
  · intro h
    apply Fin.ext
    simp only [lab, h]
    exact List.get_idxOf nodup_matrices c

/-- Two pairs of maps have the same label exactly when their orbits have the same matrix. -/
theorem lab_eq_lab_iff {w w' v v' : Fin r → Fin n} :
    lab w w' = lab v v' ↔
      orbitMatrix n (toWord w) (toWord w') = orbitMatrix n (toWord v) (toWord v') := by
  rw [Fin.ext_iff]
  exact List.idxOf_inj (orbitMatrix_mem w w')

/-- Pairs of maps with the same numbers `pairCount` have the same label. -/
theorem lab_eq_of_pairCount {w w' v v' : Fin r → Fin n}
    (h : ∀ a b, pairCount w w' a b = pairCount v v' a b) : lab w w' = lab v v' := by
  rw [lab_eq_lab_iff, orbitMatrix_toWord, orbitMatrix_toWord]
  simp only [h]

/-- Pairs of maps with the same label have the same numbers `pairCount`. -/
theorem pairCount_eq_of_lab {w w' v v' : Fin r → Fin n} (h : lab w w' = lab v v') (a b : Fin n) :
    pairCount w w' a b = pairCount v v' a b := by
  rw [lab_eq_lab_iff, orbitMatrix_toWord, orbitMatrix_toWord] at h
  have := congrArg (fun L => L.getD (n * a + b) 0) h
  simpa only [getD_flatMap_range_map n _ a.2 b.2] using this

/-- Permuting the positions does not change the numbers `pairCount`. -/
theorem pairCount_comp (w w' : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) (a b : ℕ) :
    pairCount (w ∘ σ) (w' ∘ σ) a b = pairCount w w' a b := by
  unfold pairCount
  refine Finset.card_nbij' (fun k => σ k) (fun k => σ.symm k) ?_ ?_ ?_ ?_
  · intro k hk
    simpa using hk
  · intro k hk
    simpa using hk
  · intro k _
    simp
  · intro k _
    simp

/-- The list of pairs `(a, b)` of the representative of the orbit of `A`, each `A_ab` times. -/
def repPairs (n : ℕ) (A : List ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b =>
    List.replicate (A.getD (n * a + b) 0) (a, b)

theorem representative_eq (A : List ℕ) :
    representative n A = ((repPairs n A).map Prod.fst, (repPairs n A).map Prod.snd) := rfl

/-- Each pair `(a, b)` with `a, b < n` occurs `A_ab` times in the representative. -/
theorem countP_repPairs (A : List ℕ) {a b : ℕ} (ha : a < n) (hb : b < n) :
    (repPairs n A).countP (fun p => p.1 == a && p.2 == b) = A.getD (n * a + b) 0 := by
  rw [repPairs, List.countP_flatMap, sum_map_range, Finset.sum_eq_single a]
  · simp only [Function.comp_apply]
    rw [List.countP_flatMap, sum_map_range, Finset.sum_eq_single b]
    · simp [List.countP_replicate]
    · intro b' _ hb'
      simp [List.countP_replicate, hb']
    · intro hb'
      exact absurd (Finset.mem_range.mpr hb) hb'
  · intro a' _ ha'
    simp only [Function.comp_apply]
    rw [List.countP_flatMap, sum_map_range]
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [List.countP_replicate, ha']
  · intro ha'
    exact absurd (Finset.mem_range.mpr ha) ha'

/-- The representative of a matrix of the basis has length `r`. -/
theorem length_repPairs {A : List ℕ} (hA : A ∈ matrices n r) : (repPairs n A).length = r := by
  rw [matrices, List.mem_filter, mem_words, beq_iff_eq] at hA
  obtain ⟨⟨hlen, -⟩, hsum⟩ := hA
  rw [repPairs, List.length_flatMap, sum_map_range, ← hsum, eq_flatMap_range_map hlen,
    sum_flatMap_range, ← eq_flatMap_range_map hlen]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [List.length_flatMap, List.length_replicate, sum_map_range]

/-- The entries of the pairs of the representative are less than `n`. -/
theorem lt_of_mem_repPairs {A : List ℕ} {p : ℕ × ℕ} (hp : p ∈ repPairs n A) : p.1 < n ∧ p.2 < n := by
  simp only [repPairs, List.mem_flatMap, List.mem_range, List.mem_replicate] at hp
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hp
  exact ⟨ha, hb⟩

/-- The two words of the representative of a matrix of the basis are words of maps. -/
theorem exists_toWord_representative {A : List ℕ} (hA : A ∈ matrices n r) :
    ∃ x y : Fin r → Fin n, toWord x = (representative n A).1 ∧ toWord y = (representative n A).2 := by
  rw [representative_eq]
  obtain ⟨x, hx⟩ := mem_words_iff.mp (mem_words.mpr ⟨by rw [List.length_map, length_repPairs hA],
    fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact List.mem_range.mpr (lt_of_mem_repPairs hp).1⟩ : (repPairs n A).map Prod.fst ∈ _)
  obtain ⟨y, hy⟩ := mem_words_iff.mp (mem_words.mpr ⟨by rw [List.length_map, length_repPairs hA],
    fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact List.mem_range.mpr (lt_of_mem_repPairs hp).2⟩ : (repPairs n A).map Prod.snd ∈ _)
  exact ⟨x, y, hx, hy⟩

/-- The representative of a matrix of the basis lies in its orbit. -/
theorem orbitMatrix_representative {A : List ℕ} (hA : A ∈ matrices n r) :
    orbitMatrix n (representative n A).1 (representative n A).2 = A := by
  have hlen : A.length = n * n := by
    rw [matrices, List.mem_filter, mem_words] at hA
    exact hA.1.1
  rw [representative_eq, orbitMatrix]
  have hz : List.zip ((repPairs n A).map Prod.fst) ((repPairs n A).map Prod.snd) = repPairs n A := by
    have := List.zip_unzip (repPairs n A)
    rwa [List.unzip_eq_map] at this
  rw [hz]
  conv_rhs => rw [eq_flatMap_range_map hlen]
  refine List.flatMap_congr fun a ha => List.map_congr_left fun b hb => ?_
  rw [← List.countP_eq_length_filter,
    countP_repPairs A (List.mem_range.mp ha) (List.mem_range.mp hb)]

/-- The pairs of words of length `r` over `{0, …, n - 1}` with the same orbit matrix are related by
a permutation of the positions, which preserves all orbit matrices: the labels are orbital. -/
theorem isOrbitalLabeling : IsOrbitalLabeling (lab (n := n) (r := r)) where
  exists_lab_eq c := by
    have hA : (matrices n r)[(c : ℕ)] ∈ matrices n r := List.getElem_mem _
    obtain ⟨x, y, hx, hy⟩ := exists_toWord_representative hA
    exact ⟨x, y, lab_eq_iff.mpr (by rw [hx, hy, orbitMatrix_representative hA])⟩
  exists_perm w w' v v' h := by
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq (fun k => (w k, w' k)) (fun k => (v k, v' k))
      (fun ab => by
        have := pairCount_eq_of_lab h ab.1 ab.2
        simp only [pairCount] at this
        convert this using 2 <;> ext k <;> simp [Prod.ext_iff, Fin.ext_iff])
    refine ⟨Equiv.arrowCongr σ.symm (Equiv.refl _), ?_, ?_, fun u u' => ?_⟩
    · funext k
      simpa [Equiv.arrowCongr_apply] using congrArg Prod.fst (hσ k)
    · funext k
      simpa [Equiv.arrowCongr_apply] using congrArg Prod.snd (hσ k)
    · apply lab_eq_of_pairCount
      intro a b
      exact pairCount_comp u u' σ a b

/-- The structure constants of `S_F(n, r)` count the paths of the orbital labelling: the
coefficient of `ξ_C` in `ξ_A ξ_B` is the number of words `s` with `(p, s)` in the orbit of `A` and
`(s, q)` in the orbit of `B`, for any pair `(p, q)` in the orbit of `C`. -/
theorem countsPaths (F : Type*) [Field F] : CountsPaths (lab (n := n) (r := r)) (tensor n r F) := by
  intro a b x y
  have hA : (matrices n r)[(lab x y : ℕ)] ∈ matrices n r := List.getElem_mem _
  obtain ⟨x', y', hx', hy'⟩ := exists_toWord_representative hA
  have hc : lab x' y' = lab x y := lab_eq_iff.mpr (by rw [hx', hy', orbitMatrix_representative hA])
  rw [← isOrbitalLabeling.pathCount_eq a b hc]
  simp only [tensor, structureConstant]
  rw [List.getD_eq_getElem _ _ (lab x y).2, ← hx', ← hy', length_filter_words, pathCount]
  congr 2
  ext s
  simp only [Bool.and_eq_true, beq_iff_eq, List.getD_eq_getElem _ _ a.2,
    List.getD_eq_getElem _ _ b.2, lab_eq_iff]

variable (n r) (F : Type*) [Field F]

/-- The Schur algebra `S_F(n, r)` is associative, for all `n` and `r` and over every field. -/
theorem isAssociative : IsAssociative (SchurAlgebras n r F) :=
  isAssociative_orbital isOrbitalLabeling (countsPaths F)

/-- The Schur algebra `S_F(n, r)` is unital, for all `n` and `r` and over every field: the sum of
the basis elements `ξ_A` of the diagonal matrices `A` is the identity. -/
theorem isUnital : Properties.IsUnital (SchurAlgebras n r F) :=
  isUnital_orbital isOrbitalLabeling (countsPaths F)

/-- The ring structure of `S_F(n, r)`, whose identity is the sum of the basis elements of the
diagonal matrices. -/
noncomputable instance instRing : Ring (SchurAlgebras n r F) :=
  orbitalRing isOrbitalLabeling (countsPaths F)

/-- The Schur algebra `S_F(n, r)` over a field of characteristic `0` is semisimple. -/
theorem isSemisimple [CharZero F] : IsSemisimple (SchurAlgebras n r F) :=
  isSemisimple_orbital isOrbitalLabeling (countsPaths F) (card_lab_ne_zero isOrbitalLabeling)

end General

end Catalogue.SchurAlgebras
