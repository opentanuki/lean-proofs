import Catalogue.ZeroSchurAlgebras
import Catalogue.Properties.Support.GroupsDiagrams
import Catalogue.Properties.SchurAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the 0-Schur algebras `S_0(n, r)` that the record O000264 asserts: for all `n`
and `r` and over every field, `S_0(n, r)` is associative (`isAssociative`) and unital
(`isUnital`).

The first part, kept from the earlier work, checks these claims for
`(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]` by evaluation (`isAssociative_small`,
`isUnital_small`).

The general proof works with the corner sums `c_A(i, j)` of a matrix `A`, the sums of its entries
in the first `i` rows and `j` columns, which are supermodular and monotone (`cz_supermod`,
`cz_mono`). For compatible `A` and `B` (the column sums of `A` are the row sums of `B`,
`compat_of_sums`), the numbers `genericCorner` are the max-plus products
`G(i, l) = max_j (c_A(i, j) + c_B(j, l) - c_A(n, j))` (`gz_spec`); they are supermodular
(`gz_supermod`), vanish on the axes, and equal `c_B(n, l)` and `c_A(i, n)` on the far sides. So the
entries of `A * B`, the second differences of `G`, are natural numbers whose corner sums are `G`
(`cz_star`), `A * B` is a basis matrix with the row sums of `A` and the column sums of `B`
(`star_mem`, `rowSums_star`, `colSums_star`), and the product is associative because both
bracketings have the corner sums `max_{j,k} (c_A(i, j) + c_B(j, k) + c_C(k, m) - c_A(n, j) -
c_B(n, k))` (`star_assoc`). A diagonal matrix compatible with a matrix is an identity for it on
that side (`star_diag_left`, `star_diag_right`), so the sum of the basis elements of the diagonal
matrices is the identity. -/

namespace Catalogue.ZeroSchurAlgebras

open OpenTanuki Properties 

/-- Whether the basis element of index `a` of `S_0(n, r)` is `e_A` for a diagonal matrix `A`, the
orbit of a pair `(i, i)`; the sum of these basis elements is the identity. -/
def diagonalIndex (n r a : ℕ) : Bool :=
  let A := (SchurAlgebras.matrices n r).getD a []
  (List.range n).all fun i => (List.range n).all fun j => i == j || A.getD (n * i + j) 0 == 0

/-- The structure constants of `S_0(n, r)` as natural numbers: `1` when the column sums of `A` equal
the row sums of `B` and `A * B = C`, and `0` otherwise. -/
def structureNat (n r a b c : ℕ) : ℕ :=
  let A := (SchurAlgebras.matrices n r).getD a []
  let B := (SchurAlgebras.matrices n r).getD b []
  if colSums n A = rowSums n B ∧ star n A B = (SchurAlgebras.matrices n r).getD c [] then 1 else 0

/-- The structure constants of `S_0(n, r)` are the natural numbers `structureNat n r a b c`. -/
theorem tensor_eq_structureNat (n r : ℕ) (F : Type*) [Field F]
    (a b c : Fin (SchurAlgebras.matrices n r).length) :
    tensor n r F a b c = (structureNat n r a b c : F) := by
  simp only [tensor, structureNat]
  split_ifs <;> simp

/-- The structure constants of `S_0(n, r)` for the small parameters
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
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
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
    structureNat 1 1 a b c = entry (table 1 1) a b c := by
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
    structureNat 1 2 a b c = entry (table 1 2) a b c := by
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
    structureNat 1 3 a b c = entry (table 1 3) a b c := by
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
    structureNat 2 1 a b c = entry (table 2 1) a b c := by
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
    structureNat 2 2 a b c = entry (table 2 2) a b c := by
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
    structureNat 3 1 a b c = entry (table 3 1) a b c := by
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

/-- For the parameters `1` and `1`, `S_0(n, r)` is associative. -/
private theorem isAssociative_1_1 : IsAssociative (ZeroSchurAlgebras 1 1 F) := by
  have hd : (SchurAlgebras.matrices 1 1).length = 1 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureNat 1 1) (entry (table 1 1))
    (tensor_eq_structureNat 1 1 F) (by rw [hd]; exact structureConstant_table_1_1)
    (by rw [hd]; exact table_assoc_1_1)

/-- For the parameters `1` and `1`, `S_0(n, r)` is unital. -/
private theorem isUnital_1_1 : Properties.IsUnital (ZeroSchurAlgebras 1 1 F) := by
  have hd : (SchurAlgebras.matrices 1 1).length = 1 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureNat 1 1) (entry (table 1 1))
    (tensor_eq_structureNat 1 1 F) (by rw [hd]; exact structureConstant_table_1_1) (diagonalIndex 1 1)
    (by rw [hd]; exact table_unit_1_1.1) (by rw [hd]; exact table_unit_1_1.2)

/-- For the parameters `1` and `2`, `S_0(n, r)` is associative. -/
private theorem isAssociative_1_2 : IsAssociative (ZeroSchurAlgebras 1 2 F) := by
  have hd : (SchurAlgebras.matrices 1 2).length = 1 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureNat 1 2) (entry (table 1 2))
    (tensor_eq_structureNat 1 2 F) (by rw [hd]; exact structureConstant_table_1_2)
    (by rw [hd]; exact table_assoc_1_2)

/-- For the parameters `1` and `2`, `S_0(n, r)` is unital. -/
private theorem isUnital_1_2 : Properties.IsUnital (ZeroSchurAlgebras 1 2 F) := by
  have hd : (SchurAlgebras.matrices 1 2).length = 1 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureNat 1 2) (entry (table 1 2))
    (tensor_eq_structureNat 1 2 F) (by rw [hd]; exact structureConstant_table_1_2) (diagonalIndex 1 2)
    (by rw [hd]; exact table_unit_1_2.1) (by rw [hd]; exact table_unit_1_2.2)

/-- For the parameters `1` and `3`, `S_0(n, r)` is associative. -/
private theorem isAssociative_1_3 : IsAssociative (ZeroSchurAlgebras 1 3 F) := by
  have hd : (SchurAlgebras.matrices 1 3).length = 1 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureNat 1 3) (entry (table 1 3))
    (tensor_eq_structureNat 1 3 F) (by rw [hd]; exact structureConstant_table_1_3)
    (by rw [hd]; exact table_assoc_1_3)

/-- For the parameters `1` and `3`, `S_0(n, r)` is unital. -/
private theorem isUnital_1_3 : Properties.IsUnital (ZeroSchurAlgebras 1 3 F) := by
  have hd : (SchurAlgebras.matrices 1 3).length = 1 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureNat 1 3) (entry (table 1 3))
    (tensor_eq_structureNat 1 3 F) (by rw [hd]; exact structureConstant_table_1_3) (diagonalIndex 1 3)
    (by rw [hd]; exact table_unit_1_3.1) (by rw [hd]; exact table_unit_1_3.2)

/-- For the parameters `2` and `1`, `S_0(n, r)` is associative. -/
private theorem isAssociative_2_1 : IsAssociative (ZeroSchurAlgebras 2 1 F) := by
  have hd : (SchurAlgebras.matrices 2 1).length = 4 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureNat 2 1) (entry (table 2 1))
    (tensor_eq_structureNat 2 1 F) (by rw [hd]; exact structureConstant_table_2_1)
    (by rw [hd]; exact table_assoc_2_1)

/-- For the parameters `2` and `1`, `S_0(n, r)` is unital. -/
private theorem isUnital_2_1 : Properties.IsUnital (ZeroSchurAlgebras 2 1 F) := by
  have hd : (SchurAlgebras.matrices 2 1).length = 4 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureNat 2 1) (entry (table 2 1))
    (tensor_eq_structureNat 2 1 F) (by rw [hd]; exact structureConstant_table_2_1) (diagonalIndex 2 1)
    (by rw [hd]; exact table_unit_2_1.1) (by rw [hd]; exact table_unit_2_1.2)

/-- For the parameters `2` and `2`, `S_0(n, r)` is associative. -/
private theorem isAssociative_2_2 : IsAssociative (ZeroSchurAlgebras 2 2 F) := by
  have hd : (SchurAlgebras.matrices 2 2).length = 10 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureNat 2 2) (entry (table 2 2))
    (tensor_eq_structureNat 2 2 F) (by rw [hd]; exact structureConstant_table_2_2)
    (by rw [hd]; exact table_assoc_2_2)

/-- For the parameters `2` and `2`, `S_0(n, r)` is unital. -/
private theorem isUnital_2_2 : Properties.IsUnital (ZeroSchurAlgebras 2 2 F) := by
  have hd : (SchurAlgebras.matrices 2 2).length = 10 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureNat 2 2) (entry (table 2 2))
    (tensor_eq_structureNat 2 2 F) (by rw [hd]; exact structureConstant_table_2_2) (diagonalIndex 2 2)
    (by rw [hd]; exact table_unit_2_2.1) (by rw [hd]; exact table_unit_2_2.2)

/-- For the parameters `3` and `1`, `S_0(n, r)` is associative. -/
private theorem isAssociative_3_1 : IsAssociative (ZeroSchurAlgebras 3 1 F) := by
  have hd : (SchurAlgebras.matrices 3 1).length = 9 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureNat 3 1) (entry (table 3 1))
    (tensor_eq_structureNat 3 1 F) (by rw [hd]; exact structureConstant_table_3_1)
    (by rw [hd]; exact table_assoc_3_1)

/-- For the parameters `3` and `1`, `S_0(n, r)` is unital. -/
private theorem isUnital_3_1 : Properties.IsUnital (ZeroSchurAlgebras 3 1 F) := by
  have hd : (SchurAlgebras.matrices 3 1).length = 9 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureNat 3 1) (entry (table 3 1))
    (tensor_eq_structureNat 3 1 F) (by rw [hd]; exact structureConstant_table_3_1) (diagonalIndex 3 1)
    (by rw [hd]; exact table_unit_3_1.1) (by rw [hd]; exact table_unit_3_1.2)

end Small

/-- For `(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]` and every field `F`, the 0-Schur
algebra `S_0(n, r)` is associative. -/
theorem isAssociative_small {n r : ℕ}
    (h : (n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]) (F : Type*) [Field F] :
    IsAssociative (ZeroSchurAlgebras n r F) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isAssociative_1_1 F
  · exact isAssociative_1_2 F
  · exact isAssociative_1_3 F
  · exact isAssociative_2_1 F
  · exact isAssociative_2_2 F
  · exact isAssociative_3_1 F

/-- For `(n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]` and every field `F`, the 0-Schur
algebra `S_0(n, r)` is unital. -/
theorem isUnital_small {n r : ℕ}
    (h : (n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]) (F : Type*) [Field F] :
    Properties.IsUnital (ZeroSchurAlgebras n r F) := by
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


variable {n : ℕ}

/-- The entry `(k, l)` of an `n × n` matrix written row by row. -/
def ent (n : ℕ) (A : List ℕ) (k l : ℕ) : ℕ := A.getD (n * k + l) 0

/-- The corner sums are double sums of the entries. -/
theorem corner_eq (A : List ℕ) (i j : ℕ) :
    corner n A i j = ∑ k ∈ range i, ∑ l ∈ range j, ent n A k l := by
  simp only [corner, sum_flatMap_range, sum_map_range, ent]

/-- The corner sums in the integers. -/
def cz (n : ℕ) (A : List ℕ) (i j : ℕ) : ℤ := (corner n A i j : ℤ)

theorem cz_eq (A : List ℕ) (i j : ℕ) :
    cz n A i j = ∑ k ∈ range i, ∑ l ∈ range j, (ent n A k l : ℤ) := by
  simp [cz, corner_eq]

/-- A double sum over a rectangle splits along a row and a column. -/
theorem cz_split (A : List ℕ) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    cz n A i' j' = cz n A i j' + cz n A i' j - cz n A i j +
      ∑ k ∈ Ico i i', ∑ l ∈ Ico j j', (ent n A k l : ℤ) := by
  simp only [cz_eq]
  have hr : ∀ (a b : ℕ), a ≤ b → ∀ (f : ℕ → ℤ),
      ∑ x ∈ range b, f x = ∑ x ∈ range a, f x + ∑ x ∈ Ico a b, f x :=
    fun a b hab f => (Finset.sum_range_add_sum_Ico f hab).symm
  simp only [hr i i' hi, hr j j' hj, Finset.sum_add_distrib]
  ring

/-- Corner sums are supermodular. -/
theorem cz_supermod (A : List ℕ) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    cz n A i' j + cz n A i j' ≤ cz n A i j + cz n A i' j' := by
  rw [cz_split A hi hj]
  have : (0 : ℤ) ≤ ∑ k ∈ Ico i i', ∑ l ∈ Ico j j', (ent n A k l : ℤ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  linarith

/-- Corner sums are monotone. -/
theorem cz_mono (A : List ℕ) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    cz n A i j ≤ cz n A i' j' := by
  simp only [cz_eq]
  calc ∑ k ∈ range i, ∑ l ∈ range j, (ent n A k l : ℤ)
      ≤ ∑ k ∈ range i, ∑ l ∈ range j', (ent n A k l : ℤ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr hj) fun _ _ _ => Int.natCast_nonneg _
    _ ≤ ∑ k ∈ range i', ∑ l ∈ range j', (ent n A k l : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

@[simp] theorem cz_zero_left (A : List ℕ) (j : ℕ) : cz n A 0 j = 0 := by simp [cz_eq]
@[simp] theorem cz_zero_right (A : List ℕ) (i : ℕ) : cz n A i 0 = 0 := by simp [cz_eq]

/-- The maximum `foldr max 0` of a list of natural numbers bounds each of them and is `0` or one of
them. -/
theorem foldr_max_spec : ∀ l : List ℕ,
    (∀ x ∈ l, x ≤ l.foldr max 0) ∧ (l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l)
  | [] => by simp
  | a :: l => by
    obtain ⟨h1, h2⟩ := foldr_max_spec l
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨le_max_left _ _, fun x hx => (h1 x hx).trans (le_max_right _ _)⟩, ?_⟩
    rcases le_total a (l.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inr h2)
    · rw [max_eq_left h]
      exact Or.inr (Or.inl rfl)

/-- The term `dim(F_i ∩ F'_j) + dim(F'_j ∩ F''_l) - dim F'_j` of `genericCorner`, in the integers. -/
def psi (n : ℕ) (A B : List ℕ) (i l j : ℕ) : ℤ := cz n A i j + cz n B j l - cz n A n j

/-- `genericCorner` in the integers. -/
def gz (n : ℕ) (A B : List ℕ) (i l : ℕ) : ℤ := (genericCorner n A B i l : ℤ)

/-- `genericCorner` is the largest of the terms `psi`, over `j ≤ n`. -/
theorem gz_spec (A B : List ℕ) (i l : ℕ) :
    (∀ j ≤ n, psi n A B i l j ≤ gz n A B i l) ∧ ∃ j ≤ n, gz n A B i l = psi n A B i l j := by
  obtain ⟨h1, h2⟩ := foldr_max_spec ((List.range (n + 1)).map fun j =>
    corner n A i j + corner n B j l - corner n A n j)
  have hval : genericCorner n A B i l = ((List.range (n + 1)).map fun j =>
    corner n A i j + corner n B j l - corner n A n j).foldr max 0 := rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · have := h1 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
    rw [← hval] at this
    simp only [psi, gz, cz]
    omega
  · rw [← hval] at h2
    rcases h2 with h0 | hmem
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp [gz, h0, psi]
    · obtain ⟨j, hj, hjv⟩ := List.mem_map.mp hmem
      rw [List.mem_range] at hj
      by_cases hz : genericCorner n A B i l = 0
      · refine ⟨0, Nat.zero_le _, ?_⟩
        simp [gz, hz, psi]
      · refine ⟨j, by omega, ?_⟩
        simp only [gz, psi, cz]
        omega

/-- The terms `genericCorner` are supermodular. -/
theorem gz_supermod (A B : List ℕ) (i l : ℕ) :
    gz n A B (i + 1) l + gz n A B i (l + 1) ≤ gz n A B i l + gz n A B (i + 1) (l + 1) := by
  obtain ⟨j₁, hj₁, e₁⟩ := (gz_spec (n := n) A B i (l + 1)).2
  obtain ⟨j₂, hj₂, e₂⟩ := (gz_spec (n := n) A B (i + 1) l).2
  rw [e₁, e₂]
  rcases le_total j₁ j₂ with h | h
  · have a := (gz_spec (n := n) A B i l).1 j₁ hj₁
    have b := (gz_spec (n := n) A B (i + 1) (l + 1)).1 j₂ hj₂
    have c := cz_supermod (n := n) B h (Nat.le_succ l)
    simp only [psi] at a b ⊢
    linarith
  · have a := (gz_spec (n := n) A B i l).1 j₂ hj₂
    have b := (gz_spec (n := n) A B (i + 1) (l + 1)).1 j₁ hj₁
    have c := cz_supermod (n := n) A (Nat.le_succ i) h
    simp only [psi] at a b ⊢
    linarith

/-- The compatibility of `A` and `B`: the column sums of `A` are the row sums of `B`, written
through corner sums. -/
def Compat (n : ℕ) (A B : List ℕ) : Prop := ∀ j ≤ n, cz n A n j = cz n B j n

theorem gz_zero_left {A B : List ℕ} (h : Compat n A B) {l : ℕ} (hl : l ≤ n) : gz n A B 0 l = 0 := by
  obtain ⟨j, hj, e⟩ := (gz_spec (n := n) A B 0 l).2
  have := (gz_spec (n := n) A B 0 l).1 0 (Nat.zero_le _)
  have m := cz_mono (n := n) B (le_refl j) hl
  simp only [psi, cz_zero_left, cz_zero_right] at e this
  rw [h j hj] at e
  linarith

theorem gz_zero_right {A B : List ℕ} {i : ℕ} (hi : i ≤ n) : gz n A B i 0 = 0 := by
  obtain ⟨j, hj, e⟩ := (gz_spec (n := n) A B i 0).2
  have := (gz_spec (n := n) A B i 0).1 0 (Nat.zero_le _)
  have m := cz_mono (n := n) A hi (le_refl j)
  simp only [psi, cz_zero_right] at e this
  linarith

theorem gz_top_left {A B : List ℕ} {l : ℕ} : gz n A B n l = cz n B n l := by
  obtain ⟨j, hj, e⟩ := (gz_spec (n := n) A B n l).2
  have := (gz_spec (n := n) A B n l).1 n le_rfl
  have m := cz_mono (n := n) B hj (le_refl l)
  simp only [psi] at e this
  linarith

theorem gz_top_right {A B : List ℕ} (h : Compat n A B) {i : ℕ} :
    gz n A B i n = cz n A i n := by
  obtain ⟨j, hj, e⟩ := (gz_spec (n := n) A B i n).2
  have := (gz_spec (n := n) A B i n).1 n le_rfl
  have m := cz_mono (n := n) A (le_refl i) hj
  simp only [psi] at e this
  rw [h j hj] at e
  rw [h n le_rfl] at this
  linarith

/-- Double telescoping sums. -/
theorem sum_second_diff (H : ℕ → ℕ → ℤ) (i l : ℕ) :
    ∑ k ∈ range i, ∑ m ∈ range l, (H (k + 1) (m + 1) + H k m - H k (m + 1) - H (k + 1) m) =
      H i l - H 0 l - H i 0 + H 0 0 := by
  have inner : ∀ k, ∑ m ∈ range l, (H (k + 1) (m + 1) + H k m - H k (m + 1) - H (k + 1) m) =
      (H (k + 1) l - H k l) - (H (k + 1) 0 - H k 0) := by
    intro k
    have e1 := Finset.sum_range_sub (fun m => H (k + 1) m) l
    have e2 := Finset.sum_range_sub (fun m => H k m) l
    rw [show H (k + 1) l - H k l - (H (k + 1) 0 - H k 0) =
      (H (k + 1) l - H (k + 1) 0) - (H k l - H k 0) by ring, ← e1, ← e2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [inner]
  have e1 := Finset.sum_range_sub (fun k => H k l) i
  have e2 := Finset.sum_range_sub (fun k => H k 0) i
  rw [Finset.sum_sub_distrib, e1, e2]
  ring

/-- The entries of `A * B` are the second differences of `genericCorner`. -/
theorem ent_star_z (A B : List ℕ) {i l : ℕ} (hi : i < n) (hl : l < n) :
    (ent n (star n A B) i l : ℤ) =
      gz n A B (i + 1) (l + 1) + gz n A B i l - gz n A B i (l + 1) - gz n A B (i + 1) l := by
  have he : ent n (star n A B) i l = genericCorner n A B (i + 1) (l + 1) + genericCorner n A B i l -
      genericCorner n A B i (l + 1) - genericCorner n A B (i + 1) l :=
    SchurAlgebras.getD_flatMap_range_map n _ hi hl
  rw [he]
  have := gz_supermod (n := n) A B i l
  simp only [gz] at this ⊢
  omega

/-- The corner sums of `A * B` are the numbers `genericCorner`. -/
theorem cz_star {A B : List ℕ} (h : Compat n A B) {i l : ℕ} (hi : i ≤ n) (hl : l ≤ n) :
    cz n (star n A B) i l = gz n A B i l := by
  rw [cz_eq, Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm =>
    ent_star_z A B (by simp at hk; omega) (by simp at hm; omega), sum_second_diff (gz n A B),
    gz_zero_left h hl, gz_zero_right hi, gz_zero_right (Nat.zero_le n)]
  ring

/-- `A * B` depends only on the numbers `genericCorner n A B i l` for `i, l ≤ n`. -/
theorem star_congr {A B A' B' : List ℕ}
    (h : ∀ i ≤ n, ∀ l ≤ n, genericCorner n A B i l = genericCorner n A' B' i l) :
    star n A B = star n A' B' := by
  unfold star
  refine List.flatMap_congr fun i hi => List.map_congr_left fun l hl => ?_
  rw [List.mem_range] at hi hl
  rw [h (i + 1) (by omega) (l + 1) (by omega), h i (by omega) l (by omega),
    h i (by omega) (l + 1) (by omega), h (i + 1) (by omega) l (by omega)]

/-- The product of orbits is associative for compatible matrices. -/
theorem star_assoc {A B C : List ℕ} (hAB : Compat n A B) (hBC : Compat n B C) :
    star n (star n A B) C = star n A (star n B C) := by
  have key : ∀ i ≤ n, ∀ m ≤ n, gz n (star n A B) C i m = gz n A (star n B C) i m := by
    intro i hi m hm
    let Φ : ℕ → ℕ → ℤ := fun j k =>
      cz n A i j + cz n B j k + cz n C k m - cz n A n j - cz n B n k
    have hL : ∀ j ≤ n, ∀ k ≤ n, Φ j k ≤ gz n (star n A B) C i m := by
      intro j hj k hk
      have a := (gz_spec (n := n) (star n A B) C i m).1 k hk
      have b := (gz_spec (n := n) A B i k).1 j hj
      simp only [psi, cz_star hAB hi hk, cz_star hAB le_rfl hk, gz_top_left] at a b
      simp only [Φ]
      linarith
    have hR : ∀ j ≤ n, ∀ k ≤ n, Φ j k ≤ gz n A (star n B C) i m := by
      intro j hj k hk
      have a := (gz_spec (n := n) A (star n B C) i m).1 j hj
      have b := (gz_spec (n := n) B C j m).1 k hk
      simp only [psi, cz_star hBC hj hm] at a b
      simp only [Φ]
      linarith
    obtain ⟨k₁, hk₁, e₁⟩ := (gz_spec (n := n) (star n A B) C i m).2
    obtain ⟨j₁, hj₁, f₁⟩ := (gz_spec (n := n) A B i k₁).2
    obtain ⟨j₂, hj₂, e₂⟩ := (gz_spec (n := n) A (star n B C) i m).2
    obtain ⟨k₂, hk₂, f₂⟩ := (gz_spec (n := n) B C j₂ m).2
    simp only [psi, cz_star hAB hi hk₁, cz_star hAB le_rfl hk₁, gz_top_left] at e₁
    simp only [psi, cz_star hBC hj₂ hm] at e₂
    simp only [psi] at f₁ f₂
    apply le_antisymm
    · have := hR j₁ hj₁ k₁ hk₁
      simp only [Φ] at this
      linarith
    · have := hL j₂ hj₂ k₂ hk₂
      simp only [Φ] at this
      linarith
  have key' : ∀ i ≤ n, ∀ m ≤ n,
      genericCorner n (star n A B) C i m = genericCorner n A (star n B C) i m := fun i hi m hm => by
    have := key i hi m hm
    simp only [gz] at this
    exact_mod_cast this
  exact star_congr key'

theorem getD_map_range (f : ℕ → ℕ) {l m : ℕ} (hl : l < m) : ((List.range m).map f).getD l 0 = f l := by
  simp [List.getD_eq_getElem?_getD, hl]

theorem rowSums_eq (A : List ℕ) :
    rowSums n A = (List.range n).map fun k => ∑ m ∈ range n, ent n A k m := by
  simp only [rowSums, sum_map_range, ent]

theorem colSums_eq (A : List ℕ) :
    colSums n A = (List.range n).map fun l => ∑ k ∈ range n, ent n A k l := by
  simp only [colSums, sum_map_range, ent]

/-- Equal column sums of `A` and row sums of `B` give the compatibility of corner sums. -/
theorem compat_of_sums {A B : List ℕ} (h : colSums n A = rowSums n B) : Compat n A B := by
  intro j hj
  have hl : ∀ l < n, ∑ k ∈ range n, ent n A k l = ∑ m ∈ range n, ent n B l m := by
    intro l hl
    have := congrArg (fun L => L.getD l 0) h
    simp only [colSums_eq, rowSums_eq, getD_map_range _ hl] at this
    exact this
  simp only [cz_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hlj => ?_
  have := hl l (by simp at hlj; omega)
  exact_mod_cast this

/-- A row sum is a difference of corner sums. -/
theorem row_sum_cz (X : List ℕ) (i : ℕ) :
    ∑ m ∈ range n, (ent n X i m : ℤ) = cz n X (i + 1) n - cz n X i n := by
  simp only [cz_eq, Finset.sum_range_succ]
  ring

/-- A column sum is a difference of corner sums. -/
theorem col_sum_cz (X : List ℕ) (l : ℕ) :
    ∑ k ∈ range n, (ent n X k l : ℤ) = cz n X n (l + 1) - cz n X n l := by
  simp only [cz_eq, Finset.sum_range_succ, Finset.sum_add_distrib]
  ring

theorem rowSums_star {A B : List ℕ} (h : Compat n A B) : rowSums n (star n A B) = rowSums n A := by
  rw [rowSums_eq, rowSums_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have e1 := row_sum_cz (n := n) (star n A B) i
  have e2 := row_sum_cz (n := n) A i
  rw [cz_star h (by omega) le_rfl, cz_star h (by omega) le_rfl, gz_top_right h,
    gz_top_right h] at e1
  exact_mod_cast e1.trans e2.symm

theorem colSums_star {A B : List ℕ} (h : Compat n A B) : colSums n (star n A B) = colSums n B := by
  rw [colSums_eq, colSums_eq]
  refine List.map_congr_left fun l hl => ?_
  rw [List.mem_range] at hl
  have e1 := col_sum_cz (n := n) (star n A B) l
  have e2 := col_sum_cz (n := n) B l
  rw [cz_star h le_rfl (by omega), cz_star h le_rfl (by omega), gz_top_left, gz_top_left] at e1
  exact_mod_cast e1.trans e2.symm

theorem length_star (A B : List ℕ) : (star n A B).length = n * n := by
  unfold star
  rw [SchurAlgebras.flatMap_range_map]
  simp

/-- The sum of a list of length `n * n` is its corner sum at `(n, n)`. -/
theorem sum_eq_corner {X : List ℕ} (hX : X.length = n * n) : X.sum = corner n X n n := by
  conv_lhs => rw [SchurAlgebras.eq_flatMap_range_map hX]
  rw [sum_flatMap_range, corner_eq]
  simp [sum_map_range, ent]

theorem mem_matrices_iff {X : List ℕ} {r : ℕ} :
    X ∈ SchurAlgebras.matrices n r ↔ X.length = n * n ∧ (∀ x ∈ X, x ≤ r) ∧ X.sum = r := by
  simp only [SchurAlgebras.matrices, List.mem_filter, mem_words, List.mem_range, beq_iff_eq,
    Nat.lt_succ_iff, and_assoc]

/-- The product of two compatible matrices of the basis is a matrix of the basis. -/
theorem star_mem {A B : List ℕ} {r : ℕ} (hB : B ∈ SchurAlgebras.matrices n r) (h : Compat n A B) :
    star n A B ∈ SchurAlgebras.matrices n r := by
  obtain ⟨hBl, -, hBs⟩ := mem_matrices_iff.mp hB
  have htot : (corner n (star n A B) n n : ℤ) = r := by
    have := cz_star h (le_refl n) (le_refl n)
    rw [gz_top_left] at this
    simp only [cz] at this
    rw [this, ← hBs, sum_eq_corner hBl]
  have hsum : (star n A B).sum = r := by
    rw [sum_eq_corner (length_star A B)]
    exact_mod_cast htot
  refine mem_matrices_iff.mpr ⟨length_star A B, fun x hx => ?_, hsum⟩
  rw [← hsum]
  exact List.le_sum_of_mem hx


/-! ### Diagonal matrices -/

/-- A matrix written row by row is diagonal. -/
def IsDiag (n : ℕ) (X : List ℕ) : Prop := ∀ k < n, ∀ l < n, k ≠ l → ent n X k l = 0

instance (X : List ℕ) : Decidable (IsDiag n X) := by unfold IsDiag; infer_instance

/-- The diagonal matrix with the diagonal `d`, written row by row. -/
def diagMat (n : ℕ) (d : List ℕ) : List ℕ :=
  (List.range n).flatMap fun k => (List.range n).map fun l => if k = l then d.getD k 0 else 0

theorem ent_diagMat (d : List ℕ) {k l : ℕ} (hk : k < n) (hl : l < n) :
    ent n (diagMat n d) k l = if k = l then d.getD k 0 else 0 :=
  SchurAlgebras.getD_flatMap_range_map n _ hk hl

theorem isDiag_diagMat (d : List ℕ) : IsDiag n (diagMat n d) := fun k hk l hl hkl => by
  rw [ent_diagMat d hk hl, ite_eq_right hkl]

theorem length_diagMat (d : List ℕ) : (diagMat n d).length = n * n := by
  unfold diagMat
  rw [SchurAlgebras.flatMap_range_map]
  simp

theorem cz_diag_rows {X : List ℕ} (hX : IsDiag n X) {i j : ℕ} (hji : j ≤ i) (hi : i ≤ n) :
    cz n X i j = cz n X n j := by
  simp only [cz_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hi, eq_comm, add_eq_left]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
  simp only [Finset.mem_Ico, Finset.mem_range] at hk hl
  rw [hX k (by omega) l (by omega) (by omega)]
  rfl

theorem cz_diag_cols {X : List ℕ} (hX : IsDiag n X) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    cz n X i j = cz n X n i := by
  rw [← cz_diag_rows hX (le_refl i) (hij.trans hj)]
  simp only [cz_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hij, add_eq_left]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp only [Finset.mem_Ico, Finset.mem_range] at hk hl
  rw [hX k (by omega) l (by omega) (by omega)]
  rfl

/-- A matrix of length `n * n` is determined by its corner sums. -/
theorem eq_of_cz {X Y : List ℕ} (hX : X.length = n * n) (hY : Y.length = n * n)
    (h : ∀ i ≤ n, ∀ l ≤ n, cz n X i l = cz n Y i l) : X = Y := by
  rw [SchurAlgebras.eq_flatMap_range_map hX, SchurAlgebras.eq_flatMap_range_map hY]
  refine List.flatMap_congr fun i hi => List.map_congr_left fun l hl => ?_
  rw [List.mem_range] at hi hl
  have e : ∀ Z : List ℕ, (ent n Z i l : ℤ) =
      cz n Z (i + 1) (l + 1) - cz n Z i (l + 1) - cz n Z (i + 1) l + cz n Z i l := by
    intro Z
    rw [cz_split Z (Nat.le_succ i) (Nat.le_succ l)]
    simp
    ring
  have hX' := e X
  rw [h (i + 1) (by omega) (l + 1) (by omega), h i (by omega) (l + 1) (by omega),
    h (i + 1) (by omega) l (by omega), h i (by omega) l (by omega)] at hX'
  have : (ent n X i l : ℤ) = ent n Y i l := hX'.trans (e Y).symm
  show ent n X i l = ent n Y i l
  exact_mod_cast this

/-- A diagonal matrix compatible with `B` is a left identity for `B`. -/
theorem star_diag_left {D B : List ℕ} (hD : IsDiag n D) (h : Compat n D B)
    (hB : B.length = n * n) : star n D B = B := by
  refine eq_of_cz (length_star D B) hB fun i hi l hl => ?_
  rw [cz_star h hi hl]
  obtain ⟨j, hj, e⟩ := (gz_spec (n := n) D B i l).2
  apply le_antisymm
  · rw [e]
    simp only [psi]
    rcases le_total j i with hji | hij
    · rw [cz_diag_rows hD hji hi]
      have := cz_mono (n := n) B hji (le_refl l)
      linarith
    · rw [cz_diag_cols hD hij hj, h i hi, h j hj]
      have := cz_supermod (n := n) B hij hl
      linarith
  · have := (gz_spec (n := n) D B i l).1 i hi
    simp only [psi] at this
    rw [cz_diag_rows hD (le_refl i) hi] at this
    linarith

/-- A diagonal matrix compatible with `A` on the right is a right identity for `A`. -/
theorem star_diag_right {A D : List ℕ} (hD : IsDiag n D) (h : Compat n A D)
    (hA : A.length = n * n) : star n A D = A := by
  refine eq_of_cz (length_star A D) hA fun i hi l hl => ?_
  rw [cz_star h hi hl]
  obtain ⟨j, hj, e⟩ := (gz_spec (n := n) A D i l).2
  have hsym : ∀ k ≤ n, cz n D k n = cz n D n k := fun k hk => cz_diag_cols hD hk le_rfl
  apply le_antisymm
  · rw [e]
    simp only [psi]
    rcases le_total j l with hjl | hlj
    · rw [cz_diag_cols hD hjl hl, h j hj, hsym j hj]
      have := cz_mono (n := n) A (le_refl i) hjl
      linarith
    · rw [cz_diag_rows hD hlj hj, ← hsym l hl, ← h l hl]
      have := cz_supermod (n := n) A hi hlj
      linarith
  · have := (gz_spec (n := n) A D i l).1 l hl
    simp only [psi] at this
    rw [cz_diag_rows hD (le_refl l) hl, h l hl, hsym l hl] at this
    linarith


theorem colSums_diagMat {d : List ℕ} (hd : d.length = n) : colSums n (diagMat n d) = d := by
  rw [colSums_eq]
  apply List.ext_getElem (by simp [hd])
  intro l h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  have hl : l < n := by simpa using h₁
  rw [Finset.sum_congr rfl fun k hk => ent_diagMat d (by simpa using hk) hl]
  simp [List.getD_eq_getElem?_getD, hl, hd ▸ hl]

theorem rowSums_diagMat {d : List ℕ} (hd : d.length = n) : rowSums n (diagMat n d) = d := by
  rw [rowSums_eq]
  apply List.ext_getElem (by simp [hd])
  intro k h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  have hk : k < n := by simpa using h₁
  rw [Finset.sum_congr rfl fun l hl => ent_diagMat d hk (by simpa using hl)]
  simp [List.getD_eq_getElem?_getD, hk, hd ▸ hk]

/-- A diagonal matrix of length `n * n` is the diagonal matrix of its column sums and of its row
sums. -/
theorem diag_eq_diagMat {X : List ℕ} (hX : IsDiag n X) (hl : X.length = n * n) :
    X = diagMat n (colSums n X) ∧ X = diagMat n (rowSums n X) := by
  have key : ∀ d : List ℕ, (∀ k < n, d.getD k 0 = ent n X k k) → X = diagMat n d := by
    intro d hd
    rw [SchurAlgebras.eq_flatMap_range_map hl, diagMat]
    refine List.flatMap_congr fun k hk => List.map_congr_left fun l hl' => ?_
    rw [List.mem_range] at hk hl'
    show ent n X k l = _
    by_cases hkl : k = l
    · subst hkl; rw [ite_eq_left rfl, hd k hk]
    · rw [ite_eq_right hkl, hX k hk l hl' hkl]
  constructor
  · refine key _ fun k hk => ?_
    rw [colSums_eq, getD_map_range _ hk, Finset.sum_eq_single k]
    · intro j _ hjk; exact hX j (by simp_all) k hk hjk
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · refine key _ fun k hk => ?_
    rw [rowSums_eq, getD_map_range _ hk, Finset.sum_eq_single k]
    · intro j _ hjk; exact hX k hk j (by simp_all) (Ne.symm hjk)
    · intro h; exact absurd (Finset.mem_range.mpr hk) h

theorem length_rowSums (B : List ℕ) : (rowSums n B).length = n := by simp [rowSums]
theorem length_colSums (B : List ℕ) : (colSums n B).length = n := by simp [colSums]

/-- The diagonal matrix of the row sums of a basis matrix is a basis matrix. -/
theorem diagMat_rowSums_mem {B : List ℕ} {r : ℕ} (hB : B ∈ SchurAlgebras.matrices n r) :
    diagMat n (rowSums n B) ∈ SchurAlgebras.matrices n r := by
  have hc : Compat n (diagMat n (rowSums n B)) B :=
    compat_of_sums (colSums_diagMat (length_rowSums B))
  obtain ⟨hBl, -, hBs⟩ := mem_matrices_iff.mp hB
  have hsum : (diagMat n (rowSums n B)).sum = r := by
    have := hc n le_rfl
    simp only [cz] at this
    rw [sum_eq_corner (length_diagMat _), ← hBs, sum_eq_corner hBl]
    exact_mod_cast this
  refine mem_matrices_iff.mpr ⟨length_diagMat _, fun x hx => ?_, hsum⟩
  rw [← hsum]
  exact List.le_sum_of_mem hx

/-- The diagonal matrix of the column sums of a basis matrix is a basis matrix. -/
theorem diagMat_colSums_mem {A : List ℕ} {r : ℕ} (hA : A ∈ SchurAlgebras.matrices n r) :
    diagMat n (colSums n A) ∈ SchurAlgebras.matrices n r := by
  have hc : Compat n A (diagMat n (colSums n A)) :=
    compat_of_sums (rowSums_diagMat (length_colSums A)).symm
  obtain ⟨hAl, -, hAs⟩ := mem_matrices_iff.mp hA
  have hsum : (diagMat n (colSums n A)).sum = r := by
    have := hc n le_rfl
    simp only [cz] at this
    rw [sum_eq_corner (length_diagMat _), ← hAs, sum_eq_corner hAl]
    exact_mod_cast this.symm
  refine mem_matrices_iff.mpr ⟨length_diagMat _, fun x hx => ?_, hsum⟩
  rw [← hsum]
  exact List.le_sum_of_mem hx

section Assembly

open HopfQuiverLocal

variable (n) (r : ℕ)

/-- The matrix of index `a` of the basis of `S_0(n, r)`. -/
abbrev mat (a : Fin (SchurAlgebras.matrices n r).length) : List ℕ := (SchurAlgebras.matrices n r).getD a []

theorem mat_mem (a : Fin (SchurAlgebras.matrices n r).length) : mat n r a ∈ SchurAlgebras.matrices n r := by
  rw [mat, List.getD_eq_getElem _ _ a.2]
  exact List.getElem_mem _

theorem exists_mat_eq {X : List ℕ} (hX : X ∈ SchurAlgebras.matrices n r) :
    ∃ m : Fin (SchurAlgebras.matrices n r).length, mat n r m = X := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
  exact ⟨⟨i, hi⟩, by rw [mat, List.getD_eq_getElem _ _ hi]⟩

theorem mat_inj {a b : Fin (SchurAlgebras.matrices n r).length} (h : mat n r a = mat n r b) : a = b := by
  rw [mat, mat, List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] at h
  exact Fin.ext (SchurAlgebras.nodup_matrices.getElem_inj_iff.mp h)

/-- The relation `e_A e_B = e_C` of the basis of `S_0(n, r)`. -/
def IsProd (a b c : Fin (SchurAlgebras.matrices n r).length) : Prop :=
  colSums n (mat n r a) = rowSums n (mat n r b) ∧ star n (mat n r a) (mat n r b) = mat n r c

instance (a b c : Fin (SchurAlgebras.matrices n r).length) : Decidable (IsProd n r a b c) := by
  unfold IsProd; infer_instance

theorem tensor_eq (F : Type*) [Field F] :
    tensor n r F = relTensor (IsProd n r) (fun _ _ => (1 : F)) := by
  funext a b c
  rfl

theorem isProd_assoc (a b c l : Fin (SchurAlgebras.matrices n r).length) :
    (∃ m, IsProd n r a b m ∧ IsProd n r m c l) ↔ ∃ m, IsProd n r b c m ∧ IsProd n r a m l := by
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hAB := compat_of_sums h1
    have hbc : colSums n (mat n r b) = rowSums n (mat n r c) := by
      rw [← colSums_star hAB, h2, h3]
    have hBC := compat_of_sums hbc
    obtain ⟨m', hm'⟩ := exists_mat_eq n r (star_mem (mat_mem n r c) hBC)
    refine ⟨m', ⟨hbc, hm'.symm⟩, ⟨by rw [hm', rowSums_star hBC]; exact h1, ?_⟩⟩
    rw [hm', ← star_assoc hAB hBC, h2, h4]
  · rintro ⟨m, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hBC := compat_of_sums h1
    have hab : colSums n (mat n r a) = rowSums n (mat n r b) := by
      rw [h3, ← h2, rowSums_star hBC]
    have hAB := compat_of_sums hab
    obtain ⟨m', hm'⟩ := exists_mat_eq n r (star_mem (mat_mem n r b) hAB)
    refine ⟨m', ⟨hab, hm'.symm⟩, ⟨by rw [hm', colSums_star hAB]; exact h1, ?_⟩⟩
    rw [hm', star_assoc hAB hBC, h2, h4]

theorem tensor_assoc (F : Type*) [Field F] : IsAssoc (tensor n r F) := by
  rw [tensor_eq]
  exact relTensor_assoc _ _ (fun a b c c' h h' => mat_inj n r (h.2.symm.trans h'.2))
    (isProd_assoc n r) (fun _ _ _ _ _ _ _ _ _ _ => rfl)

/-- The 0-Schur algebra `S_0(n, r)` is associative, for all `n` and `r` and over every field. -/
theorem isAssociative (F : Type*) [Field F] : IsAssociative (ZeroSchurAlgebras n r F) :=
  isAssociative_iff.2 (StructAlg.mul_assoc_of_isAssoc (tensor_assoc n r F))

/-- The sum of the basis elements of the diagonal matrices is a left identity. -/
theorem unit_isLeftUnit (F : Type*) [Field F] :
    IsLeftUnit (relTensor (IsProd n r) fun _ _ => (1 : F))
      (fun i => if IsDiag n (mat n r i) then 1 else 0) := by
  refine relTensor_isLeftUnit _ (fun i => IsDiag n (mat n r i)) fun j k => ?_
  obtain ⟨iD, hiD⟩ := exists_mat_eq n r (diagMat_rowSums_mem (mat_mem n r j))
  have hjl := (mem_matrices_iff.mp (mat_mem n r j)).1
  have char : ∀ i, (IsDiag n (mat n r i) ∧ IsProd n r i j k) ↔ (i = iD ∧ j = k) := by
    intro i
    constructor
    · rintro ⟨hd, h1, h2⟩
      have hi : mat n r i = mat n r iD := by
        rw [hiD, (diag_eq_diagMat hd (mem_matrices_iff.mp (mat_mem n r i)).1).1, h1]
      have hiD' := mat_inj n r hi
      subst hiD'
      refine ⟨rfl, mat_inj n r ?_⟩
      rw [← h2, star_diag_left hd (compat_of_sums h1) hjl]
    · rintro ⟨hi, hjk⟩
      subst hjk
      rw [hi]
      have hd : IsDiag n (mat n r iD) := hiD ▸ isDiag_diagMat _
      have h1 : colSums n (mat n r iD) = rowSums n (mat n r j) := by
        rw [hiD, colSums_diagMat (length_rowSums _)]
      exact ⟨hd, h1, star_diag_left hd (compat_of_sums h1) hjl⟩
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Finset.card_eq_one]
    refine ⟨iD, Finset.ext fun i => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [char]
    simp
  · rw [ite_eq_right hjk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hjk ((char i).mp hi).2

/-- The sum of the basis elements of the diagonal matrices is a right identity. -/
theorem unit_isRightUnit (F : Type*) [Field F] :
    IsRightUnit (relTensor (IsProd n r) fun _ _ => (1 : F))
      (fun i => if IsDiag n (mat n r i) then 1 else 0) := by
  refine relTensor_isRightUnit _ (fun i => IsDiag n (mat n r i)) fun i k => ?_
  obtain ⟨iD, hiD⟩ := exists_mat_eq n r (diagMat_colSums_mem (mat_mem n r i))
  have hil := (mem_matrices_iff.mp (mat_mem n r i)).1
  have char : ∀ j, (IsDiag n (mat n r j) ∧ IsProd n r i j k) ↔ (j = iD ∧ i = k) := by
    intro j
    constructor
    · rintro ⟨hd, h1, h2⟩
      have hj : mat n r j = mat n r iD := by
        rw [hiD, (diag_eq_diagMat hd (mem_matrices_iff.mp (mat_mem n r j)).1).2, ← h1]
      have hjD := mat_inj n r hj
      subst hjD
      refine ⟨rfl, mat_inj n r ?_⟩
      rw [← h2, star_diag_right hd (compat_of_sums h1) hil]
    · rintro ⟨hj, hik⟩
      subst hik
      rw [hj]
      have hd : IsDiag n (mat n r iD) := hiD ▸ isDiag_diagMat _
      have h1 : colSums n (mat n r i) = rowSums n (mat n r iD) := by
        rw [hiD, rowSums_diagMat (length_colSums _)]
      exact ⟨hd, h1, star_diag_right hd (compat_of_sums h1) hil⟩
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl, Finset.card_eq_one]
    refine ⟨iD, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [char]
    simp
  · rw [ite_eq_right hik, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact hik ((char j).mp hj).2

/-- The 0-Schur algebra `S_0(n, r)` is unital, for all `n` and `r` and over every field: the sum of
the basis elements `e_D` of the diagonal matrices `D` is the identity. -/
theorem isUnital (F : Type*) [Field F] : Properties.IsUnital (ZeroSchurAlgebras n r F) := by
  have hl := unit_isLeftUnit n r F
  have hr := unit_isRightUnit n r F
  rw [← tensor_eq] at hl hr
  exact ⟨⟨_, fun x => ⟨StructAlg.mul_of_isLeftUnit hl x, StructAlg.mul_of_isRightUnit hr x⟩⟩⟩

end Assembly

end General

end Catalogue.ZeroSchurAlgebras
