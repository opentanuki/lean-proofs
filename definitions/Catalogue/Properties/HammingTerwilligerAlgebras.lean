import Catalogue.HammingTerwilligerAlgebras
import Catalogue.Properties.Support.GroupsDiagrams

/-! The properties of the Terwilliger algebras `𝒜_{q,n}` of the Hamming schemes for small `n` and
`q`, toward the claims of the record O000284.

The record asserts that `𝒜_{q,n}` is associative and unital for all `n` and `q ≥ 2`. These claims
are proved here for `(n, q) ∈ [(1, 2), (1, 3), (2, 2)]` (`isAssociative_small`, `isUnital_small`),
by evaluation: the table `table n q` of structure constants is checked against the definition by
`decide` (`structureConstant_table_*`), together with the equations of associativity and the
equations that make the sum of the matrices `M^{i,i}_{i,i}`, which is the identity matrix, an
identity. The general case, which holds because the products are those of matrices, is not proved
here. -/

namespace Catalogue.HammingTerwilligerAlgebras

open OpenTanuki Properties 

/-- Whether the basis element of index `a` of `𝒜_{q,n}` is a matrix `M^{i,i}_{i,i}`, whose entries
are those of the pairs `(u, u)` with `|S(u)| = i`; the sum of these basis elements is the identity
matrix. -/
def diagonalIndex (n q a : ℕ) : Bool :=
  let s := (quads n q).getD a []
  s.getD 0 0 == s.getD 1 0 && s.getD 0 0 == s.getD 2 0 && s.getD 0 0 == s.getD 3 0

/-- The structure constants of `𝒜_{q,n}` for the small parameters
`(n, q) ∈ [(1, 2), (1, 3), (2, 2)]`, as a table: entry `c` of entry `b` of row `a` is the
coefficient of the basis element `c` in the product of the basis elements `a` and `b`. -/
def table : ℕ → ℕ → List (List (List ℕ))
  | 1, 2 => [[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0]],
      [[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]]
  | 1, 3 => [[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]],
      [[0, 0, 1, 0, 0], [0, 0, 0, 1, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0]],
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]]
  | 2, 2 => [[[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]]
  | _, _ => []

/-- The entry `c` of entry `b` of row `a` of a table. -/
def entry (t : List (List (List ℕ))) (a b c : ℕ) : ℕ := ((t.getD a []).getD b []).getD c 0

/-- For the parameters `1` and `2`, the structure constants are those of `table 1 2`. -/
theorem structureConstant_table_1_2 : ∀ a < 4, ∀ b < 4, ∀ c < 4,
    structureConstant 1 2 a b c = entry (table 1 2) a b c := by
  decide +kernel

/-- For the parameters `1` and `2`, the table satisfies the equations of associativity. -/
theorem table_assoc_1_2 : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4,
    ((List.range 4).map fun m => entry (table 1 2) i j m * entry (table 1 2) m k l).sum =
      ((List.range 4).map fun m => entry (table 1 2) j k m * entry (table 1 2) i m l).sum := by
  decide +kernel

/-- For the parameters `1` and `2`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_1_2 :
    (∀ j < 4, ∀ k < 4, ((List.range 4).map fun i =>
      if diagonalIndex 1 2 i then entry (table 1 2) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 4, ∀ k < 4, ((List.range 4).map fun i =>
      if diagonalIndex 1 2 i then entry (table 1 2) j i k else 0).sum = if j = k then 1 else 0 := by
  decide +kernel

/-- For the parameters `1` and `3`, the structure constants are those of `table 1 3`. -/
theorem structureConstant_table_1_3 : ∀ a < 5, ∀ b < 5, ∀ c < 5,
    structureConstant 1 3 a b c = entry (table 1 3) a b c := by
  decide +kernel

/-- For the parameters `1` and `3`, the table satisfies the equations of associativity. -/
theorem table_assoc_1_3 : ∀ i < 5, ∀ j < 5, ∀ k < 5, ∀ l < 5,
    ((List.range 5).map fun m => entry (table 1 3) i j m * entry (table 1 3) m k l).sum =
      ((List.range 5).map fun m => entry (table 1 3) j k m * entry (table 1 3) i m l).sum := by
  decide +kernel

/-- For the parameters `1` and `3`, the sum of the basis elements selected by `diagonalIndex` is an
identity of the table. -/
theorem table_unit_1_3 :
    (∀ j < 5, ∀ k < 5, ((List.range 5).map fun i =>
      if diagonalIndex 1 3 i then entry (table 1 3) i j k else 0).sum = if j = k then 1 else 0) ∧
    ∀ j < 5, ∀ k < 5, ((List.range 5).map fun i =>
      if diagonalIndex 1 3 i then entry (table 1 3) j i k else 0).sum = if j = k then 1 else 0 := by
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

section Small

variable (F : Type*) [Field F]

/-- For the parameters `1` and `2`, `𝒜_{q,n}` is associative. -/
private theorem isAssociative_1_2 (hq : 2 ≤ 2) : IsAssociative (HammingTerwilligerAlgebras 1 2 hq F) := by
  have hd : (quads 1 2).length = 4 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 1 2) (entry (table 1 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_2)
    (by rw [hd]; exact table_assoc_1_2)

/-- For the parameters `1` and `2`, `𝒜_{q,n}` is unital. -/
private theorem isUnital_1_2 (hq : 2 ≤ 2) : Properties.IsUnital (HammingTerwilligerAlgebras 1 2 hq F) := by
  have hd : (quads 1 2).length = 4 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 1 2) (entry (table 1 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_2) (diagonalIndex 1 2)
    (by rw [hd]; exact table_unit_1_2.1) (by rw [hd]; exact table_unit_1_2.2)

/-- For the parameters `1` and `3`, `𝒜_{q,n}` is associative. -/
private theorem isAssociative_1_3 (hq : 2 ≤ 3) : IsAssociative (HammingTerwilligerAlgebras 1 3 hq F) := by
  have hd : (quads 1 3).length = 5 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 1 3) (entry (table 1 3))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_3)
    (by rw [hd]; exact table_assoc_1_3)

/-- For the parameters `1` and `3`, `𝒜_{q,n}` is unital. -/
private theorem isUnital_1_3 (hq : 2 ≤ 3) : Properties.IsUnital (HammingTerwilligerAlgebras 1 3 hq F) := by
  have hd : (quads 1 3).length = 5 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 1 3) (entry (table 1 3))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_1_3) (diagonalIndex 1 3)
    (by rw [hd]; exact table_unit_1_3.1) (by rw [hd]; exact table_unit_1_3.2)

/-- For the parameters `2` and `2`, `𝒜_{q,n}` is associative. -/
private theorem isAssociative_2_2 (hq : 2 ≤ 2) : IsAssociative (HammingTerwilligerAlgebras 2 2 hq F) := by
  have hd : (quads 2 2).length = 10 := by decide +kernel
  exact GroupsDiagrams.isAssociative_of_natTable (structureConstant 2 2) (entry (table 2 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_2_2)
    (by rw [hd]; exact table_assoc_2_2)

/-- For the parameters `2` and `2`, `𝒜_{q,n}` is unital. -/
private theorem isUnital_2_2 (hq : 2 ≤ 2) : Properties.IsUnital (HammingTerwilligerAlgebras 2 2 hq F) := by
  have hd : (quads 2 2).length = 10 := by decide +kernel
  exact GroupsDiagrams.isUnital_of_natTable (structureConstant 2 2) (entry (table 2 2))
    (fun _ _ _ => rfl) (by rw [hd]; exact structureConstant_table_2_2) (diagonalIndex 2 2)
    (by rw [hd]; exact table_unit_2_2.1) (by rw [hd]; exact table_unit_2_2.2)

end Small

/-- For `(n, q) ∈ [(1, 2), (1, 3), (2, 2)]` and every field `F`, the Terwilliger algebra `𝒜_{q,n}`
is associative. -/
theorem isAssociative_small {n q : ℕ} (hq : 2 ≤ q)
    (h : (n, q) ∈ [(1, 2), (1, 3), (2, 2)]) (F : Type*) [Field F] :
    IsAssociative (HammingTerwilligerAlgebras n q hq F) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isAssociative_1_2 F hq
  · exact isAssociative_1_3 F hq
  · exact isAssociative_2_2 F hq

/-- For `(n, q) ∈ [(1, 2), (1, 3), (2, 2)]` and every field `F`, the Terwilliger algebra `𝒜_{q,n}`
is unital. -/
theorem isUnital_small {n q : ℕ} (hq : 2 ≤ q)
    (h : (n, q) ∈ [(1, 2), (1, 3), (2, 2)]) (F : Type*) [Field F] :
    Properties.IsUnital (HammingTerwilligerAlgebras n q hq F) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isUnital_1_2 F hq
  · exact isUnital_1_3 F hq
  · exact isUnital_2_2 F hq

end Catalogue.HammingTerwilligerAlgebras
