import Catalogue.SchurAlgebras
import Catalogue.Properties.Support.GroupsDiagrams

/-! The properties of the Schur algebras `S_F(n, r)` for small `n` and `r`, toward the claims of the
record O000263.

The record asserts that `S_F(n, r)` is associative and unital for all `n` and `r`, and semisimple in
characteristic `0`. Associativity and unitality are proved here for
`(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]` (`isAssociative_small`,
`isUnital_small`), by evaluation: the table `table n r` of structure constants is checked against
the definition by `decide` (`structureConstant_table_*`), together with the equations of
associativity and the equations that make the sum of the basis elements `ξ_A` of the diagonal
matrices `A` an identity. The general case, which holds because `S_F(n, r)` is an algebra of
endomorphisms, and the semisimplicity in characteristic `0` are not proved here. -/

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

end Catalogue.SchurAlgebras
