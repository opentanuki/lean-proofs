import Catalogue.FominKirillovE3Deformations
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the PBW deformations `D_3(α_1, α_2)` of the Fomin-Kirillov algebra `E_3` that
the record O000274 asserts, and their commutativity.

The structure constants of `D_3(α_1, α_2)` are polynomials in `α_1` and `α_2` with integer
coefficients, and `FominKirillovE3Deformations.sparse` lists their terms `(k, c, (e_1, e_2))`, each
contributing `c α_1^{e_1} α_2^{e_2}` to the coefficient of the `k`-th basis element. The
associativity equations are polynomial identities in `α_1` and `α_2`, which `sparseCheck` decides by
evaluation, term by term (`sparse_check`), so that they hold for all `α_1` and `α_2` in every field
(`tensor_assoc`).

* `D_3(α_1, α_2)` is associative (`isAssociative`) and unital, with identity the basis element `1`
  (`isUnital`), over every field `F` and for all `α_1, α_2 ∈ F`; the properties module declares
  the ring structure (`instRing`) that the definition module leaves out.
* It is not commutative (`not_isCommutative`): the coordinate of `ca` at the basis element
  `(a - b)c` is `1`, while `ac` is the basis element `ac`, whose coordinate there is `0`.

The claim that `D_3(α_1, α_2)` is semisimple when `F` is algebraically closed and
`(3α_1 - α_2)(α_1 + α_2) ≠ 0` is not proved here. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace FominKirillovE3Deformations

/-- The table's term `k, e_1, e_2, s, c` as the triple `(k, (-1)^s c, (e_1, e_2))`. -/
def toTriple (t : List ℕ) : ℕ × ℤ × (ℕ × ℕ) :=
  (t.getD 0 0, (-1) ^ t.getD 3 0 * (t.getD 4 0 : ℤ), (t.getD 1 0, t.getD 2 0))

/-- The terms of the products of the basis elements as triples `(k, c, (e_1, e_2))`, the entry
`(i, j)` for the product of the `i`-th and `j`-th basis elements, each contributing
`c α_1^{e_1} α_2^{e_2}` to the coefficient of the `k`-th basis element. It is `table` read through
`toTriple` (`terms_map`). -/
def sparseTable : List (List (List (ℕ × ℤ × (ℕ × ℕ)))) :=
  [[[(0, 1, (0, 0))], [(1, 1, (0, 0))], [(2, 1, (0, 0))], [(3, 1, (0, 0))], [(4, 1, (0, 0))], [(5, 1, (0, 0))], [(6, 1, (0, 0))], [(7, 1, (0, 0))], [(8, 1, (0, 0))], [(9, 1, (0, 0))], [(10, 1, (0, 0))], [(11, 1, (0, 0))]],
    [[(1, 1, (0, 0))], [(0, 1, (1, 0))], [(0, -1, (1, 0)), (0, 1, (0, 1)), (3, -1, (0, 0)), (5, 1, (0, 0)), (6, -1, (0, 0)), (8, 1, (0, 0))], [(1, -1, (1, 0)), (1, 1, (0, 1)), (2, -1, (1, 0)), (4, 1, (1, 0)), (7, -1, (0, 0)), (9, 1, (0, 0))], [(5, 1, (0, 0)), (6, -2, (0, 0)), (8, 1, (0, 0))], [(4, 1, (1, 0)), (7, -2, (0, 0)), (9, 1, (0, 0))], [(7, -1, (0, 0)), (9, 1, (0, 0))], [(6, -1, (1, 0)), (8, 1, (1, 0))], [(9, 1, (0, 0))], [(8, 1, (1, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1)), (6, -3, (1, 0)), (6, 1, (0, 1)), (8, 2, (1, 0)), (11, -1, (0, 0))], [(4, 3, (2, 0)), (4, -1, (1, 1)), (7, -3, (1, 0)), (7, 1, (0, 1)), (9, 2, (1, 0)), (10, -1, (1, 0))]],
    [[(2, 1, (0, 0))], [(3, 1, (0, 0))], [(0, 1, (1, 0))], [(1, 1, (1, 0))], [(6, -1, (0, 0)), (8, 1, (0, 0))], [(7, -1, (0, 0)), (9, 1, (0, 0))], [(4, -1, (1, 0)), (10, 1, (0, 0))], [(5, -1, (1, 0)), (11, 1, (0, 0))], [(10, 1, (0, 0))], [(11, 1, (0, 0))], [(8, 1, (1, 0))], [(9, 1, (1, 0))]],
    [[(3, 1, (0, 0))], [(2, 1, (1, 0))], [(1, -1, (1, 0)), (2, -1, (1, 0)), (2, 1, (0, 1)), (4, 1, (1, 0)), (7, -1, (0, 0)), (9, 1, (0, 0))], [(0, -1, (2, 0)), (3, -1, (1, 0)), (3, 1, (0, 1)), (5, 1, (1, 0)), (6, -1, (1, 0)), (8, 1, (1, 0))], [(4, 2, (1, 0)), (7, -1, (0, 0)), (9, 1, (0, 0)), (10, -1, (0, 0))], [(5, 2, (1, 0)), (6, -1, (1, 0)), (8, 1, (1, 0)), (11, -1, (0, 0))], [(5, 1, (1, 0))], [(4, 1, (2, 0))], [(11, 1, (0, 0))], [(10, 1, (1, 0))], [(4, 3, (2, 0)), (4, -1, (1, 1)), (7, -3, (1, 0)), (7, 1, (0, 1)), (9, 2, (1, 0)), (9, -1, (0, 1)), (10, -1, (1, 0)), (10, 1, (0, 1))], [(5, 3, (2, 0)), (5, -1, (1, 1)), (6, -3, (2, 0)), (6, 1, (1, 1)), (8, 2, (2, 0)), (8, -1, (1, 1)), (11, -1, (1, 0)), (11, 1, (0, 1))]],
    [[(4, 1, (0, 0))], [(5, 1, (0, 0))], [(6, 1, (0, 0))], [(7, 1, (0, 0))], [(8, 1, (0, 0))], [(9, 1, (0, 0))], [(10, 1, (0, 0))], [(11, 1, (0, 0))], [(4, 3, (1, 0)), (4, -1, (0, 1))], [(5, 3, (1, 0)), (5, -1, (0, 1))], [(6, 3, (1, 0)), (6, -1, (0, 1))], [(7, 3, (1, 0)), (7, -1, (0, 1))]],
    [[(5, 1, (0, 0))], [(4, 1, (1, 0))], [(4, 2, (1, 0)), (7, -1, (0, 0)), (9, 1, (0, 0)), (10, -1, (0, 0))], [(5, 2, (1, 0)), (6, -1, (1, 0)), (8, 1, (1, 0)), (11, -1, (0, 0))], [(4, 3, (1, 0)), (4, -1, (0, 1)), (9, 1, (0, 0)), (10, -2, (0, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1)), (8, 1, (1, 0)), (11, -2, (0, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1)), (11, -1, (0, 0))], [(4, 3, (2, 0)), (4, -1, (1, 1)), (10, -1, (1, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1))], [(4, 3, (2, 0)), (4, -1, (1, 1))], [(4, 6, (2, 0)), (4, -2, (1, 1)), (7, -3, (1, 0)), (7, 1, (0, 1)), (9, 3, (1, 0)), (9, -1, (0, 1)), (10, -3, (1, 0)), (10, 1, (0, 1))], [(5, 6, (2, 0)), (5, -2, (1, 1)), (6, -3, (2, 0)), (6, 1, (1, 1)), (8, 3, (2, 0)), (8, -1, (1, 1)), (11, -3, (1, 0)), (11, 1, (0, 1))]],
    [[(6, 1, (0, 0))], [(7, 1, (0, 0))], [(4, 1, (1, 0))], [(5, 1, (1, 0))], [(4, 3, (1, 0)), (4, -1, (0, 1)), (10, -1, (0, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1)), (11, -1, (0, 0))], [(6, 3, (1, 0)), (6, -1, (0, 1)), (8, -1, (1, 0))], [(7, 3, (1, 0)), (7, -1, (0, 1)), (9, -1, (1, 0))], [(6, 3, (1, 0)), (6, -1, (0, 1))], [(7, 3, (1, 0)), (7, -1, (0, 1))], [(4, 3, (2, 0)), (4, -1, (1, 1))], [(5, 3, (2, 0)), (5, -1, (1, 1))]],
    [[(7, 1, (0, 0))], [(6, 1, (1, 0))], [(5, 2, (1, 0)), (5, -1, (0, 1)), (6, -1, (1, 0)), (6, 1, (0, 1)), (8, 1, (1, 0)), (11, -1, (0, 0))], [(4, 2, (2, 0)), (4, -1, (1, 1)), (7, -1, (1, 0)), (7, 1, (0, 1)), (9, 1, (1, 0)), (10, -1, (1, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1)), (6, -3, (1, 0)), (6, 1, (0, 1)), (8, 2, (1, 0)), (11, -1, (0, 0))], [(4, 3, (2, 0)), (4, -1, (1, 1)), (7, -3, (1, 0)), (7, 1, (0, 1)), (9, 2, (1, 0)), (10, -1, (1, 0))], [(9, 1, (1, 0))], [(8, 1, (2, 0))], [(7, 3, (1, 0)), (7, -1, (0, 1))], [(6, 3, (2, 0)), (6, -1, (1, 1))], [(5, 6, (2, 0)), (5, -5, (1, 1)), (5, 1, (0, 2)), (6, -3, (2, 0)), (6, 4, (1, 1)), (6, -1, (0, 2)), (8, 3, (2, 0)), (8, -1, (1, 1)), (11, -3, (1, 0)), (11, 1, (0, 1))], [(4, 6, (3, 0)), (4, -5, (2, 1)), (4, 1, (1, 2)), (7, -3, (2, 0)), (7, 4, (1, 1)), (7, -1, (0, 2)), (9, 3, (2, 0)), (9, -1, (1, 1)), (10, -3, (2, 0)), (10, 1, (1, 1))]],
    [[(8, 1, (0, 0))], [(9, 1, (0, 0))], [(10, 1, (0, 0))], [(11, 1, (0, 0))], [(4, 3, (1, 0)), (4, -1, (0, 1))], [(5, 3, (1, 0)), (5, -1, (0, 1))], [(6, 3, (1, 0)), (6, -1, (0, 1))], [(7, 3, (1, 0)), (7, -1, (0, 1))], [(8, 3, (1, 0)), (8, -1, (0, 1))], [(9, 3, (1, 0)), (9, -1, (0, 1))], [(10, 3, (1, 0)), (10, -1, (0, 1))], [(11, 3, (1, 0)), (11, -1, (0, 1))]],
    [[(9, 1, (0, 0))], [(8, 1, (1, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1)), (6, -3, (1, 0)), (6, 1, (0, 1)), (8, 2, (1, 0)), (11, -1, (0, 0))], [(4, 3, (2, 0)), (4, -1, (1, 1)), (7, -3, (1, 0)), (7, 1, (0, 1)), (9, 2, (1, 0)), (10, -1, (1, 0))], [(5, 3, (1, 0)), (5, -1, (0, 1)), (6, -6, (1, 0)), (6, 2, (0, 1)), (8, 3, (1, 0)), (8, -1, (0, 1))], [(4, 3, (2, 0)), (4, -1, (1, 1)), (7, -6, (1, 0)), (7, 2, (0, 1)), (9, 3, (1, 0)), (9, -1, (0, 1))], [(7, -3, (1, 0)), (7, 1, (0, 1)), (9, 3, (1, 0)), (9, -1, (0, 1))], [(6, -3, (2, 0)), (6, 1, (1, 1)), (8, 3, (2, 0)), (8, -1, (1, 1))], [(9, 3, (1, 0)), (9, -1, (0, 1))], [(8, 3, (2, 0)), (8, -1, (1, 1))], [(5, 9, (2, 0)), (5, -6, (1, 1)), (5, 1, (0, 2)), (6, -9, (2, 0)), (6, 6, (1, 1)), (6, -1, (0, 2)), (8, 6, (2, 0)), (8, -2, (1, 1)), (11, -3, (1, 0)), (11, 1, (0, 1))], [(4, 9, (3, 0)), (4, -6, (2, 1)), (4, 1, (1, 2)), (7, -9, (2, 0)), (7, 6, (1, 1)), (7, -1, (0, 2)), (9, 6, (2, 0)), (9, -2, (1, 1)), (10, -3, (2, 0)), (10, 1, (1, 1))]],
    [[(10, 1, (0, 0))], [(11, 1, (0, 0))], [(8, 1, (1, 0))], [(9, 1, (1, 0))], [(6, -3, (1, 0)), (6, 1, (0, 1)), (8, 3, (1, 0)), (8, -1, (0, 1))], [(7, -3, (1, 0)), (7, 1, (0, 1)), (9, 3, (1, 0)), (9, -1, (0, 1))], [(4, -3, (2, 0)), (4, 1, (1, 1)), (10, 3, (1, 0)), (10, -1, (0, 1))], [(5, -3, (2, 0)), (5, 1, (1, 1)), (11, 3, (1, 0)), (11, -1, (0, 1))], [(10, 3, (1, 0)), (10, -1, (0, 1))], [(11, 3, (1, 0)), (11, -1, (0, 1))], [(8, 3, (2, 0)), (8, -1, (1, 1))], [(9, 3, (2, 0)), (9, -1, (1, 1))]],
    [[(11, 1, (0, 0))], [(10, 1, (1, 0))], [(4, 3, (2, 0)), (4, -1, (1, 1)), (7, -3, (1, 0)), (7, 1, (0, 1)), (9, 2, (1, 0)), (9, -1, (0, 1)), (10, -1, (1, 0)), (10, 1, (0, 1))], [(5, 3, (2, 0)), (5, -1, (1, 1)), (6, -3, (2, 0)), (6, 1, (1, 1)), (8, 2, (2, 0)), (8, -1, (1, 1)), (11, -1, (1, 0)), (11, 1, (0, 1))], [(4, 6, (2, 0)), (4, -2, (1, 1)), (7, -3, (1, 0)), (7, 1, (0, 1)), (9, 3, (1, 0)), (9, -1, (0, 1)), (10, -3, (1, 0)), (10, 1, (0, 1))], [(5, 6, (2, 0)), (5, -2, (1, 1)), (6, -3, (2, 0)), (6, 1, (1, 1)), (8, 3, (2, 0)), (8, -1, (1, 1)), (11, -3, (1, 0)), (11, 1, (0, 1))], [(5, 3, (2, 0)), (5, -1, (1, 1))], [(4, 3, (3, 0)), (4, -1, (2, 1))], [(11, 3, (1, 0)), (11, -1, (0, 1))], [(10, 3, (2, 0)), (10, -1, (1, 1))], [(4, 9, (3, 0)), (4, -6, (2, 1)), (4, 1, (1, 2)), (7, -9, (2, 0)), (7, 6, (1, 1)), (7, -1, (0, 2)), (9, 6, (2, 0)), (9, -5, (1, 1)), (9, 1, (0, 2)), (10, -3, (2, 0)), (10, 4, (1, 1)), (10, -1, (0, 2))], [(5, 9, (3, 0)), (5, -6, (2, 1)), (5, 1, (1, 2)), (6, -9, (3, 0)), (6, 6, (2, 1)), (6, -1, (1, 2)), (8, 6, (3, 0)), (8, -5, (2, 1)), (8, 1, (1, 2)), (11, -3, (2, 0)), (11, 4, (1, 1)), (11, -1, (0, 2))]]]

/-- The terms of the product of the `i`-th and `j`-th basis elements as triples. -/
def sparse (i j : ℕ) : List (ℕ × ℤ × (ℕ × ℕ)) := (sparseTable.getD i []).getD j []

/-- The table read through `toTriple` is `sparseTable`, and its terms are nonempty lists, checked
by evaluation. -/
def tableCheck : Bool :=
  (List.range 12).all fun i => (List.range 12).all fun j =>
    ((terms i j).map toTriple == sparse i j) && (terms i j).all fun t => !t.isEmpty

private theorem tableCheck_eq : tableCheck = true := by
  decide +kernel

/-- The table read through `toTriple` is the sparse table. -/
theorem terms_map (i j : Fin 12) : (terms i j).map toTriple = sparse i j := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 tableCheck_eq i (List.mem_range.2 i.isLt)) j
    (List.mem_range.2 j.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Every term of the table is a nonempty list. -/
theorem terms_ne_nil (i j : Fin 12) : ∀ t ∈ terms i j, t ≠ [] := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 tableCheck_eq i (List.mem_range.2 i.isLt)) j
    (List.mem_range.2 j.isLt)
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact h.2

/-- Every term of the sparse table has an index below `12`, checked by evaluation. -/
private theorem sparse_lt_check : ((List.range 12).all fun i => (List.range 12).all fun j =>
    (sparse i j).all fun t => decide (t.1 < 12)) = true := by
  decide +kernel

/-- Every term of the sparse table has an index below `12`. -/
theorem sparse_lt (i j : Fin 12) : ∀ t ∈ sparse i j, t.1 < 12 := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 sparse_lt_check i (List.mem_range.2 i.isLt)) j
    (List.mem_range.2 j.isLt)
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-- The product of keys, the product of monomials `α_1^{e_1} α_2^{e_2}`. -/
def mulKey (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, a.2 + b.2)

/-- The associativity checks with first index `i`. -/
def rowCheck (i : ℕ) : Bool :=
  (List.range 12).all fun j => (List.range 12).all fun k => sparseCheck mulKey sparse i j k

private theorem rowCheck_0 : rowCheck 0 = true := by
  decide +kernel

private theorem rowCheck_1 : rowCheck 1 = true := by
  decide +kernel

private theorem rowCheck_2 : rowCheck 2 = true := by
  decide +kernel

private theorem rowCheck_3 : rowCheck 3 = true := by
  decide +kernel

private theorem rowCheck_4 : rowCheck 4 = true := by
  decide +kernel

private theorem rowCheck_5 : rowCheck 5 = true := by
  decide +kernel

private theorem rowCheck_6 : rowCheck 6 = true := by
  decide +kernel

private theorem rowCheck_7 : rowCheck 7 = true := by
  decide +kernel

private theorem rowCheck_8 : rowCheck 8 = true := by
  decide +kernel

private theorem rowCheck_9 : rowCheck 9 = true := by
  decide +kernel

private theorem rowCheck_10 : rowCheck 10 = true := by
  decide +kernel

private theorem rowCheck_11 : rowCheck 11 = true := by
  decide +kernel

/-- The associativity equations hold term by term, checked by evaluation for each first index. -/
theorem sparse_check (i j k : Fin 12) : sparseCheck mulKey sparse i j k = true := by
  have h : rowCheck i = true := by
    fin_cases i
    exacts [rowCheck_0, rowCheck_1, rowCheck_2, rowCheck_3, rowCheck_4, rowCheck_5, rowCheck_6,
      rowCheck_7, rowCheck_8, rowCheck_9, rowCheck_10, rowCheck_11]
  exact List.all_eq_true.1 (List.all_eq_true.1 h j (List.mem_range.2 j.isLt)) k
    (List.mem_range.2 k.isLt)

variable {F : Type*} [Field F] {α₁ α₂ : F}

/-- The monomial `α_1^{e_1} α_2^{e_2}` of a key `(e_1, e_2)`. -/
def monomial (α₁ α₂ : F) (e : ℕ × ℕ) : F := α₁ ^ e.1 * α₂ ^ e.2

/-- The structure constants are the values of the sparse table. -/
theorem tensor_eq (i j k : Fin 12) :
    tensor F α₁ α₂ i j k = sparseVal (monomial α₁ α₂) (sparse i j) k := by
  rw [← terms_map]
  simp only [tensor, sparseVal, List.filter_map, List.map_map]
  have hfilter : ((terms i j).filter fun t => t.head? = some (k : ℕ)) =
      (terms i j).filter ((fun t => decide (t.1 = (k : ℕ))) ∘ toTriple) := by
    refine List.filter_congr fun t ht => ?_
    obtain ⟨a, t', rfl⟩ := List.exists_cons_of_ne_nil (terms_ne_nil i j t ht)
    simp [toTriple]
  rw [hfilter]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, monomial, toTriple]
  push_cast
  ring

/-- The structure constants satisfy the associativity equations, for all `α_1` and `α_2`. -/
theorem tensor_assoc : IsAssoc (tensor F α₁ α₂) := fun i j k l =>
  assoc_of_sparseCheck (tensor F α₁ α₂) (monomial α₁ α₂) mulKey
    (fun a b => by simp only [monomial, mulKey, pow_add]; ring) sparse tensor_eq sparse_lt i j k
    (sparse_check i j k) l

/-- The products with the basis element `1`, the index `0`. -/
theorem sparse_zero_left : ∀ j : Fin 12, sparse ((0 : Fin 12) : ℕ) j = [((j : ℕ), 1, (0, 0))] := by
  decide +kernel

/-- The products with the basis element `1` on the right. -/
theorem sparse_zero_right : ∀ i : Fin 12, sparse i ((0 : Fin 12) : ℕ) = [((i : ℕ), 1, (0, 0))] := by
  decide +kernel

/-- The coordinates of the identity, the basis element `1` with index `0`. -/
def one (F : Type*) [Field F] : Fin 12 → F := fun i => if i = 0 then 1 else 0

/-- The basis element `1` is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor F α₁ α₂) (one F) := by
  intro j k
  rw [sum_eq_single 0 (fun b _ hb => by simp only [one, hb, ite_false, zero_mul])
    (fun h => absurd (mem_univ 0) h)]
  simp only [one, ite_true, one_mul]
  rw [tensor_eq, sparse_zero_left]
  by_cases h : j = k
  · subst h; simp [sparseVal, monomial]
  · simp [sparseVal, h, Fin.val_eq_val]

/-- The basis element `1` is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor F α₁ α₂) (one F) := by
  intro i k
  rw [sum_eq_single 0 (fun b _ hb => by simp only [one, hb, ite_false, zero_mul])
    (fun h => absurd (mem_univ 0) h)]
  simp only [one, ite_true, one_mul]
  rw [tensor_eq, sparse_zero_right]
  by_cases h : i = k
  · subst h; simp [sparseVal, monomial]
  · simp [sparseVal, h, Fin.val_eq_val]

end FominKirillovE3Deformations

/-- `D_3(α_1, α_2)` is an associative ring with identity the basis element `1`. -/
noncomputable instance FominKirillovE3Deformations.instRing (F : Type*) [Field F] (α₁ α₂ : F) :
    Ring (FominKirillovE3Deformations F α₁ α₂) :=
  StructAlg.ring (show StructAlg _ _ from FominKirillovE3Deformations.one F)
    (StructAlg.mul_of_isLeftUnit FominKirillovE3Deformations.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit FominKirillovE3Deformations.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc FominKirillovE3Deformations.tensor_assoc)

/-- `D_3(α_1, α_2)` is an associative unital `F`-algebra. -/
noncomputable instance FominKirillovE3Deformations.instAlgebra (F : Type*) [Field F] (α₁ α₂ : F) :
    Algebra F (FominKirillovE3Deformations F α₁ α₂) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

namespace FominKirillovE3Deformations

/-- `D_3(α_1, α_2)` is associative over every field `F`, for all `α_1, α_2 ∈ F`. -/
theorem isAssociative (F : Type*) [Field F] (α₁ α₂ : F) :
    IsAssociative (FominKirillovE3Deformations F α₁ α₂) :=
  isAssociative_ring

/-- `D_3(α_1, α_2)` is unital, with identity the basis element `1`, over every field `F`, for all
`α_1, α_2 ∈ F`. -/
theorem isUnital (F : Type*) [Field F] (α₁ α₂ : F) :
    Properties.IsUnital (FominKirillovE3Deformations F α₁ α₂) :=
  isUnital_ring

/-- `D_3(α_1, α_2)` is not commutative over any field `F`, for any `α_1, α_2 ∈ F`: the coordinate of
`ca` at the basis element `(a - b) c` (index `5`) is `1`, while that of `ac` is `0`. -/
theorem not_isCommutative (F : Type*) [Field F] (α₁ α₂ : F) :
    ¬IsCommutative (FominKirillovE3Deformations F α₁ α₂) :=
  not_isCommutative_of_tensor (i := 1) (j := 2) (k := 5) (by
    rw [tensor_eq, tensor_eq, show sparse (1 : Fin 12) (2 : Fin 12) =
        [(0, -1, (1, 0)), (0, 1, (0, 1)), (3, -1, (0, 0)), (5, 1, (0, 0)), (6, -1, (0, 0)),
          (8, 1, (0, 0))] by decide +kernel,
      show sparse (2 : Fin 12) (1 : Fin 12) = [(3, 1, (0, 0))] by decide +kernel]
    simp [sparseVal, monomial])

end FominKirillovE3Deformations

end Catalogue
