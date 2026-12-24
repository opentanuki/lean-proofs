import Catalogue.HammingTerwilligerAlgebras
import Catalogue.Properties.Support.GroupsDiagrams
import Catalogue.Properties.Support.UnprovedAlgebras

/-! The properties of the Terwilliger algebras `𝒜_{q,n}` of the Hamming schemes that the record
O000284 asserts: for every `n`, every `q ≥ 2`, and every field, `𝒜_{q,n}` is associative
(`isAssociative`) and unital (`isUnital`).

The first part, kept from the earlier work, checks these claims for
`(n, q) ∈ [(1, 2), (1, 3), (2, 2)]` by evaluation (`isAssociative_small`, `isUnital_small`).

The general proof identifies the words of length `n` over `{0, …, q - 1}` with the maps
`Fin n → Fin q` (`toWord`), whose parameters `[i, j, t, p]` are numbers of positions
(`params_toWord`); the label of a pair is the index of its parameters among those of the basis
matrices (`lab`). Each position of a pair of words has one of five types, `(0, 0)`, `(0, b)`,
`(a, 0)`, `(a, a)`, and `(a, b)` with `a ≠ b`, for nonzero letters (`posType`), and the numbers of
positions of each type are determined by `n` and the parameters (`typeCount_eqs`). So two pairs with
the same parameters are related by a permutation of the positions followed, at each position, by a
permutation of the letters that fixes `0` (`exists_perm_of_posType`), which preserves all
parameters (`card_comp_perm`): the labels are orbital (`isOrbitalLabeling`), the orbits of the
stabilizer of the zero word in the automorphism group of the Hamming scheme. The first pair with
given parameters is a representative of its orbit, so the structure constants count paths of the
labelling (`countsPaths`), and the theorems on orbital algebras of
`Catalogue.Properties.Support.UnprovedAlgebras` give associativity and the identity
`∑ M^{i,i}_{i,i}`. -/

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

/-! ### All `n` and `q` -/

section General

open Properties.UnprovedAlgebras Finset


variable {n q : ℕ}

/-! ### The parameters of a pair of words -/

/-- The size `|S(u)|` of the support of a map `u : Fin n → Fin q`. -/
def suppCard (u : Fin n → Fin q) : ℕ := #{k | (u k : ℕ) ≠ 0}

/-- The size `|S(u) ∩ S(v)|`. -/
def bothCard (u v : Fin n → Fin q) : ℕ := #{k | (u k : ℕ) ≠ 0 ∧ (v k : ℕ) ≠ 0}

/-- The number of positions `k` with `u_k = v_k ≠ 0`. -/
def agreeCard (u v : Fin n → Fin q) : ℕ := #{k | (u k : ℕ) ≠ 0 ∧ (u k : ℕ) = v k}

/-- Combining two words of maps letter by letter. -/
theorem zipWith_toWord {α : Type*} (f : ℕ → ℕ → α) (u v : Fin n → Fin q) :
    List.zipWith f (toWord u) (toWord v) = List.ofFn fun k => f (u k) (v k) := by
  apply List.ext_getElem
  · simp [toWord]
  · intro i h₁ h₂
    simp [toWord]

/-- The parameters `[i, j, t, p]` of the pair of words of two maps. -/
theorem params_toWord (u v : Fin n → Fin q) :
    params (toWord u) (toWord v) = [suppCard u, suppCard v, bothCard u v, agreeCard u v] := by
  simp only [params, suppSize, zipWith_toWord]
  simp only [toWord, length_filter_ofFn, suppCard, bothCard, agreeCard]
  simp [bne_iff_ne]

/-- A number of positions is at most `n`. -/
theorem card_filter_le_n (P : Fin n → Prop) [DecidablePred P] : #{k | P k} ≤ n :=
  (card_filter_le _ _).trans (by simp)

/-- The parameters of a pair of words are those of one of the basis matrices. -/
theorem params_mem (u v : Fin n → Fin q) : params (toWord u) (toWord v) ∈ quads n q := by
  rw [quads, List.mem_filter, mem_words]
  refine ⟨⟨by rw [params_toWord]; rfl, fun x hx => ?_⟩, ?_⟩
  · rw [params_toWord] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine List.mem_range.mpr (Nat.lt_succ_of_le ?_)
    rcases hx with rfl | rfl | rfl | rfl <;> exact card_filter_le_n _
  · rw [List.any_eq_true]
    refine ⟨(toWord u, toWord v), ?_, by simp⟩
    simp only [wordPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    exact ⟨toWord u, mem_words_iff.mpr ⟨u, rfl⟩, toWord v, mem_words_iff.mpr ⟨v, rfl⟩, rfl, rfl⟩

/-- The parameters of the basis matrices are listed once each. -/
theorem nodup_quads : (quads n q).Nodup :=
  (nodup_words List.nodup_range _).filter _

/-- The label of a pair of maps: the index of the basis matrix containing their pair of words. -/
def lab (u v : Fin n → Fin q) : Fin (quads n q).length :=
  ⟨(quads n q).idxOf (params (toWord u) (toWord v)), List.idxOf_lt_length_of_mem (params_mem u v)⟩

theorem lab_eq_iff {u v : Fin n → Fin q} {c : Fin (quads n q).length} :
    lab u v = c ↔ params (toWord u) (toWord v) = (quads n q)[(c : ℕ)] := by
  constructor
  · rintro rfl
    exact (List.getElem_idxOf _).symm
  · intro h
    apply Fin.ext
    simp only [lab, h]
    exact List.get_idxOf nodup_quads c

theorem lab_eq_lab_iff {u v u' v' : Fin n → Fin q} :
    lab u v = lab u' v' ↔ params (toWord u) (toWord v) = params (toWord u') (toWord v') := by
  rw [Fin.ext_iff]
  exact List.idxOf_inj (params_mem u v)

/-- The first pair of words with the parameters of a basis matrix is the pair of words of two maps
with these parameters. -/
theorem exists_representative {s : List ℕ} (hs : s ∈ quads n q) :
    ∃ x y : Fin n → Fin q, toWord x = (representative n q s).1 ∧
      toWord y = (representative n q s).2 ∧ params (toWord x) (toWord y) = s := by
  rw [quads, List.mem_filter] at hs
  have hsome := List.find?_isSome.mpr (List.any_eq_true.mp hs.2)
  obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.mem_of_find?_eq_some huv
  have hp := List.find?_some huv
  simp only [wordPairs, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨u, hu, v, hv, rfl⟩ := hmem
  obtain ⟨x, rfl⟩ := mem_words_iff.mp hu
  obtain ⟨y, rfl⟩ := mem_words_iff.mp hv
  refine ⟨x, y, ?_, ?_, by simpa using hp⟩ <;> simp [representative, huv]

/-! ### The orbits of the stabilizer of the zero word -/

/-- The type of a position of a pair of letters `(a, b)`: `0` for `(0, 0)`, `1` for `(0, b ≠ 0)`,
`2` for `(a ≠ 0, 0)`, `3` for `a = b ≠ 0`, and `4` for distinct nonzero letters. -/
def posType (a b : ℕ) : ℕ :=
  if a = 0 then (if b = 0 then 0 else 1) else if b = 0 then 2 else if a = b then 3 else 4

theorem posType_lt (a b : ℕ) : posType a b < 5 := by
  unfold posType
  split_ifs <;> omega

/-- Two pairs of letters of the same type are related by a permutation of the letters that fixes
`0`. -/
theorem exists_perm_of_posType [NeZero q] {a b a' b' : Fin q}
    (h : posType a b = posType a' b') :
    ∃ π : Equiv.Perm (Fin q), π 0 = 0 ∧ π a = a' ∧ π b = b' := by
  have z : ∀ x : Fin q, (x : ℕ) = 0 ↔ x = 0 := fun x => by rw [Fin.ext_iff, Fin.val_zero]
  have e : ∀ x y : Fin q, (x : ℕ) = y ↔ x = y := fun x y => Fin.ext_iff.symm
  unfold posType at h
  simp only [z, e] at h
  rcases eq_or_ne a 0 with ha | ha <;> rcases eq_or_ne b 0 with hb | hb <;>
    rcases eq_or_ne a' 0 with ha' | ha' <;> rcases eq_or_ne b' 0 with hb' | hb' <;>
    simp only [ha, hb, ha', hb', ↓reduceIte] at h
  all_goals try first | omega | (split_ifs at h <;> omega)
  · exact ⟨1, rfl, by simp [ha, ha'], by simp [hb, hb']⟩
  · refine ⟨Equiv.swap b b', ?_, ?_, ?_⟩
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hb')
    · rw [ha, ha']; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hb')
    · exact Equiv.swap_apply_left b b'
  · refine ⟨Equiv.swap a a', ?_, ?_, ?_⟩
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha')
    · exact Equiv.swap_apply_left a a'
    · rw [hb, hb']; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha')
  · by_cases hab : a = b <;> by_cases hab' : a' = b' <;> simp only [hab, hab', ↓reduceIte] at h <;>
      (try omega)
    · subst hab hab'
      exact ⟨Equiv.swap a a', Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha'),
        Equiv.swap_apply_left a a', Equiv.swap_apply_left a a'⟩
    · set b₁ := Equiv.swap a a' b with hb₁
      have hb₁0 : b₁ ≠ 0 := by
        intro h0
        have : b = Equiv.swap a a' 0 := by rw [← h0, hb₁, Equiv.swap_apply_self]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha')] at this
        exact hb this
      have hb₁a' : a' ≠ b₁ := by
        intro h'
        have h1 : Equiv.swap a a' b₁ = b := by rw [hb₁, Equiv.swap_apply_self]
        rw [← h', Equiv.swap_apply_right] at h1
        exact hab h1
      refine ⟨(Equiv.swap a a').trans (Equiv.swap b₁ b'), ?_, ?_, ?_⟩
      · simp only [Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha'),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hb₁0) (Ne.symm hb')]
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hb₁a' hab'
      · simp only [Equiv.trans_apply]
        rw [← hb₁, Equiv.swap_apply_left]

/-- The number of positions of type `t` of a pair of maps. -/
def typeCount (u v : Fin n → Fin q) (t : ℕ) : ℕ := #{k | posType (u k) (v k) = t}

/-- A number of positions defined by their types is a sum of numbers `typeCount`. -/
theorem card_of_types (u v : Fin n → Fin q) (P : Fin n → Prop) [DecidablePred P] (S : Finset ℕ)
    (hP : ∀ k, P k ↔ posType (u k) (v k) ∈ S) :
    #{k | P k} = ∑ t ∈ S, typeCount u v t := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun k => posType (u k) (v k)) (t := S)
    (fun k hk => (hP k).mp (Finset.mem_filter.mp hk).2)]
  refine Finset.sum_congr rfl fun t ht => ?_
  unfold typeCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(hP k).mpr (h ▸ ht), h⟩

/-- The numbers of positions of each type are determined by `n` and the parameters. -/
theorem typeCount_eqs (u v : Fin n → Fin q) :
    typeCount u v 0 + typeCount u v 1 + typeCount u v 2 + typeCount u v 3 + typeCount u v 4 = n ∧
    typeCount u v 2 + typeCount u v 3 + typeCount u v 4 = suppCard u ∧
    typeCount u v 1 + typeCount u v 3 + typeCount u v 4 = suppCard v ∧
    typeCount u v 3 + typeCount u v 4 = bothCard u v ∧
    typeCount u v 3 = agreeCard u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := card_of_types u v (fun _ => True) {0, 1, 2, 3, 4} (fun k => by
      have := posType_lt (u k) (v k)
      simp only [true_iff, Finset.mem_insert, Finset.mem_singleton]
      omega)
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
    simp [Finset.sum_insert] at h
    omega
  · rw [suppCard, card_of_types u v (fun k => (u k : ℕ) ≠ 0) {2, 3, 4} (fun k => by
      simp only [posType, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> simp_all)]
    simp [Finset.sum_insert]
    ring
  · rw [suppCard, card_of_types u v (fun k => (v k : ℕ) ≠ 0) {1, 3, 4} (fun k => by
      simp only [posType, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> simp_all)]
    simp [Finset.sum_insert]
    ring
  · rw [bothCard, card_of_types u v (fun k => (u k : ℕ) ≠ 0 ∧ (v k : ℕ) ≠ 0) {3, 4} (fun k => by
      simp only [posType, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> simp_all)]
    simp [Finset.sum_insert]
  · rw [agreeCard, card_of_types u v (fun k => (u k : ℕ) ≠ 0 ∧ (u k : ℕ) = v k) {3} (fun k => by
      simp only [posType, Finset.mem_singleton]
      split_ifs <;> simp_all)]
    simp

/-- A permutation of the positions followed by permutations of the letters at each position
preserves every number of positions defined by a relation that these permutations preserve. -/
theorem card_comp_perm (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin q))
    (Q : Fin q → Fin q → Prop) [DecidableRel Q] (hQ : ∀ k x y, Q (π k x) (π k y) ↔ Q x y)
    (w w' : Fin n → Fin q) :
    #{k | Q (π k (w (σ k))) (π k (w' (σ k)))} = #{k | Q (w k) (w' k)} := by
  rw [Finset.filter_congr (fun k _ => hQ k (w (σ k)) (w' (σ k)))]
  refine Finset.card_nbij' (fun k => σ k) (fun k => σ.symm k) ?_ ?_ ?_ ?_ <;> intro k hk <;>
    simp_all

/-- The parameters of the pairs of words of length `n` over `{0, …, q - 1}` are orbital: two pairs
with the same parameters are related by a permutation of the positions followed by permutations
of the letters fixing `0`, which preserve all parameters. -/
theorem isOrbitalLabeling : IsOrbitalLabeling (lab (n := n) (q := q)) where
  exists_lab_eq c := by
    have hs : (quads n q)[(c : ℕ)] ∈ quads n q := List.getElem_mem _
    obtain ⟨x, y, -, -, hp⟩ := exists_representative hs
    exact ⟨x, y, lab_eq_iff.mpr hp⟩
  exists_perm u v u' v' h := by
    rw [lab_eq_lab_iff, params_toWord, params_toWord] at h
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨e0, e1, e2, e3, e4⟩ := typeCount_eqs u v
    obtain ⟨f0, f1, f2, f3, f4⟩ := typeCount_eqs u' v'
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq (fun k => posType (u k) (v k))
      (fun k => posType (u' k) (v' k)) (fun t => by
        show typeCount u v t = typeCount u' v' t
        by_cases ht : t < 5
        · interval_cases t <;> omega
        · have hz : ∀ (x y : Fin n → Fin q), typeCount x y t = 0 := fun x y =>
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ hk =>
              ht (hk ▸ posType_lt _ _))
          rw [hz, hz])
    have hπ : ∀ k, ∃ π : Equiv.Perm (Fin q), (∀ x : Fin q, (x : ℕ) = 0 → π x = x) ∧
        π (u (σ k)) = u' k ∧ π (v (σ k)) = v' k := by
      intro k
      have : NeZero q := ⟨by have := (u k).pos; omega⟩
      obtain ⟨π, h0, ha, hb⟩ := exists_perm_of_posType (hσ k)
      refine ⟨π, fun x hx => ?_, ha, hb⟩
      have : x = 0 := Fin.ext (by rw [hx, Fin.val_zero])
      rw [this, h0]
    choose π hπ0 hπu hπv using hπ
    have hπ0' : ∀ k (x : Fin q), (π k x : ℕ) = 0 ↔ (x : ℕ) = 0 := by
      intro k x
      constructor
      · intro hx
        have h' := (π k).injective (hπ0 k (π k x) hx)
        rw [h'] at hx
        exact hx
      · intro hx
        rw [hπ0 k x hx]
        exact hx
    let g : Equiv.Perm (Fin n → Fin q) :=
      (Equiv.arrowCongr σ.symm (Equiv.refl _)).trans (Equiv.piCongrRight π)
    have hg : ∀ w k, g w k = π k (w (σ k)) := fun w k => by
      simp [g, Equiv.arrowCongr_apply, Equiv.piCongrRight_apply]
    refine ⟨g, funext fun k => by rw [hg, hπu], funext fun k => by rw [hg, hπv], fun w w' => ?_⟩
    rw [lab_eq_lab_iff, params_toWord, params_toWord]
    simp only [suppCard, bothCard, agreeCard, hg]
    have hsupp : ∀ w : Fin n → Fin q, #{k | (π k (w (σ k)) : ℕ) ≠ 0} = #{k | (w k : ℕ) ≠ 0} :=
      fun w => card_comp_perm σ π (fun x _ => (x : ℕ) ≠ 0)
        (fun k x _ => by rw [ne_eq, hπ0' k x]) w w
    rw [hsupp w, hsupp w',
      card_comp_perm σ π (fun x y => (x : ℕ) ≠ 0 ∧ (y : ℕ) ≠ 0)
        (fun k x y => by rw [ne_eq, ne_eq, hπ0' k x, hπ0' k y]) w w',
      card_comp_perm σ π (fun x y => (x : ℕ) ≠ 0 ∧ (x : ℕ) = y)
        (fun k x y => by rw [ne_eq, hπ0' k x, Fin.val_inj, Fin.val_inj, (π k).injective.eq_iff]) w w']

/-- The structure constants of the Terwilliger algebra count the paths of the orbital labelling. -/
theorem countsPaths (F : Type*) [Field F] :
    CountsPaths (lab (n := n) (q := q)) (tensor n q F) := by
  intro a b x y
  have hs : (quads n q)[(lab x y : ℕ)] ∈ quads n q := List.getElem_mem _
  obtain ⟨x', y', hx', hy', hp⟩ := exists_representative hs
  have hc : lab x' y' = lab x y := lab_eq_iff.mpr hp
  rw [← isOrbitalLabeling.pathCount_eq a b hc]
  simp only [tensor, structureConstant]
  rw [List.getD_eq_getElem _ _ (lab x y).2, ← hx', ← hy', length_filter_words, pathCount]
  congr 2
  ext s
  simp only [Bool.and_eq_true, beq_iff_eq, List.getD_eq_getElem _ _ a.2,
    List.getD_eq_getElem _ _ b.2, lab_eq_iff]

variable (n q) (hq : 2 ≤ q) (F : Type*) [Field F]

/-- The Terwilliger algebra `𝒜_{q,n}` of the Hamming scheme is associative, for every `n`, every
`q ≥ 2`, and every field. -/
theorem isAssociative : IsAssociative (HammingTerwilligerAlgebras n q hq F) :=
  isAssociative_orbital isOrbitalLabeling (countsPaths F)

/-- The Terwilliger algebra `𝒜_{q,n}` of the Hamming scheme is unital, for every `n`, every
`q ≥ 2`, and every field: the sum of the basis matrices `M^{i,i}_{i,i}` is the identity. -/
theorem isUnital : Properties.IsUnital (HammingTerwilligerAlgebras n q hq F) :=
  isUnital_orbital isOrbitalLabeling (countsPaths F)

end General

end Catalogue.HammingTerwilligerAlgebras
