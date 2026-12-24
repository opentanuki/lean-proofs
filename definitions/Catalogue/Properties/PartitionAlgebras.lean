import Catalogue.PartitionAlgebras
import Catalogue.Properties.Families.DiagramAlgebras

/-! The properties of the partition algebras `P_n(δ)` for small `n`, toward the claims of the record
O000260, and their commutativity.

The record asserts that `P_n(δ)` is associative and unital for every `n`. These claims are proved
here for `n ≤ 2` (`isAssociative_of_le`, `isUnital_of_le`), by evaluation: for each such `n` the
tables `productTable n` and `weightTable n` list, for every pair of basis diagrams `d_a` and `d_b`,
the index of the diagram obtained by stacking `d_a` above `d_b` and the number of components removed
from the middle row, which `decide` checks against the definition (`stack_table_*`), together with
the distinctness of the diagrams (`diagram_injective`) and the equations of associativity and of the
identity between the tables. The general case rests on the combinatorics of stacking diagrams, which
the list-based definition does not expose, and is not proved here.

The algebra is commutative for `n ≤ 1` (`isCommutative`), and it is not commutative for `n = 2`
(`not_isCommutative_of_le`); that it is not commutative for every larger `n` is not proved here. -/

namespace Catalogue.PartitionAlgebras

open OpenTanuki Properties DiagramAlgebras

/-- The table of products of `P_n(δ)` for small `n`: entry `b` of row `a` is the index of the
diagram obtained by stacking `d_a` above `d_b`. -/
def productTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0, 1],
    [1, 1]]
  | 2 => [[0, 1, 2, 3, 4, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4],
    [0, 1, 2, 3, 4, 0, 1, 1, 2, 3, 4, 2, 4, 3, 4],
    [0, 1, 2, 3, 4, 3, 2, 4, 1, 0, 1, 4, 2, 3, 4],
    [3, 4, 4, 3, 4, 3, 3, 4, 3, 3, 4, 4, 4, 3, 4],
    [3, 4, 4, 3, 4, 3, 4, 4, 4, 3, 4, 4, 4, 3, 4],
    [5, 7, 11, 13, 14, 5, 5, 7, 5, 5, 7, 11, 11, 13, 14],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    [5, 7, 11, 13, 14, 5, 7, 7, 11, 13, 14, 11, 14, 13, 14],
    [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14],
    [9, 10, 12, 13, 14, 9, 9, 10, 9, 9, 10, 12, 12, 13, 14],
    [9, 10, 12, 13, 14, 9, 10, 10, 12, 13, 14, 12, 14, 13, 14],
    [5, 7, 11, 13, 14, 13, 11, 14, 7, 5, 7, 14, 11, 13, 14],
    [9, 10, 12, 13, 14, 13, 12, 14, 10, 9, 10, 14, 12, 13, 14],
    [13, 14, 14, 13, 14, 13, 13, 14, 13, 13, 14, 14, 14, 13, 14],
    [13, 14, 14, 13, 14, 13, 14, 14, 14, 13, 14, 14, 14, 13, 14]]
  | _ => []

/-- The table of weights of `P_n(δ)` for small `n`: entry `b` of row `a` is the number of components
removed from the middle row when `d_a` is placed above `d_b`, so that `d_a d_b = δ^κ d_c`. -/
def weightTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0, 0],
    [0, 1]]
  | 2 => [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2, 2]]
  | _ => []

/-- The entry `b` of row `a` of a table. -/
def entry (t : List (List ℕ)) (a b : ℕ) : ℕ := (t.getD a []).getD b 0

/-- The number of basis diagrams for `n ≤ 2`. -/
theorem dim_eq :
    (diagrams 0).length = 1 ∧
      (diagrams 1).length = 2 ∧
      (diagrams 2).length = 15 := by
  decide +kernel

/-- For `n = 0`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 0`, with the
weight listed in `weightTable 0`. -/
theorem stack_table_zero : ∀ a < 1, ∀ b < 1,
    stack 0 (diagram 0 a) (diagram 0 b) = diagram 0 (entry (productTable 0) a b) ∧
      middleComponents 0 (diagram 0 a) (diagram 0 b) = entry (weightTable 0) a b ∧
      entry (productTable 0) a b < 1 := by
  decide +kernel

/-- For `n = 0`, the basis diagrams are distinct. -/
theorem diagram_injective_zero : ∀ a < 1, ∀ b < 1, diagram 0 a = diagram 0 b → a = b := by
  decide +kernel

/-- For `n = 0`, the tables satisfy the equations of associativity. -/
theorem table_assoc_zero : ∀ a < 1, ∀ b < 1, ∀ c < 1,
    entry (productTable 0) (entry (productTable 0) a b) c =
        entry (productTable 0) a (entry (productTable 0) b c) ∧
      entry (weightTable 0) a b + entry (weightTable 0) (entry (productTable 0) a b) c =
        entry (weightTable 0) b c + entry (weightTable 0) a (entry (productTable 0) b c) := by
  decide +kernel

/-- For `n = 1`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 1`, with the
weight listed in `weightTable 1`. -/
theorem stack_table_one : ∀ a < 2, ∀ b < 2,
    stack 1 (diagram 1 a) (diagram 1 b) = diagram 1 (entry (productTable 1) a b) ∧
      middleComponents 1 (diagram 1 a) (diagram 1 b) = entry (weightTable 1) a b ∧
      entry (productTable 1) a b < 2 := by
  decide +kernel

/-- For `n = 1`, the basis diagrams are distinct. -/
theorem diagram_injective_one : ∀ a < 2, ∀ b < 2, diagram 1 a = diagram 1 b → a = b := by
  decide +kernel

/-- For `n = 1`, the tables satisfy the equations of associativity. -/
theorem table_assoc_one : ∀ a < 2, ∀ b < 2, ∀ c < 2,
    entry (productTable 1) (entry (productTable 1) a b) c =
        entry (productTable 1) a (entry (productTable 1) b c) ∧
      entry (weightTable 1) a b + entry (weightTable 1) (entry (productTable 1) a b) c =
        entry (weightTable 1) b c + entry (weightTable 1) a (entry (productTable 1) b c) := by
  decide +kernel

/-- For `n = 2`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 2`, with the
weight listed in `weightTable 2`. -/
theorem stack_table_two : ∀ a < 15, ∀ b < 15,
    stack 2 (diagram 2 a) (diagram 2 b) = diagram 2 (entry (productTable 2) a b) ∧
      middleComponents 2 (diagram 2 a) (diagram 2 b) = entry (weightTable 2) a b ∧
      entry (productTable 2) a b < 15 := by
  decide +kernel

/-- For `n = 2`, the basis diagrams are distinct. -/
theorem diagram_injective_two : ∀ a < 15, ∀ b < 15, diagram 2 a = diagram 2 b → a = b := by
  decide +kernel

/-- For `n = 2`, the tables satisfy the equations of associativity. -/
theorem table_assoc_two : ∀ a < 15, ∀ b < 15, ∀ c < 15,
    entry (productTable 2) (entry (productTable 2) a b) c =
        entry (productTable 2) a (entry (productTable 2) b c) ∧
      entry (weightTable 2) a b + entry (weightTable 2) (entry (productTable 2) a b) c =
        entry (weightTable 2) b c + entry (weightTable 2) a (entry (productTable 2) b c) := by
  decide +kernel

/-- The identity diagram has the index `identityIndex n` for `n ≤ 2`. -/
def identityIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 6
  | _ => 0

/-- For `n = 0`, the diagram of index `identityIndex 0` is an identity of the tables. -/
theorem table_unit_zero : identityIndex 0 < 1 ∧ ∀ a < 1,
    entry (productTable 0) (identityIndex 0) a = a ∧
      entry (productTable 0) a (identityIndex 0) = a ∧
      entry (weightTable 0) (identityIndex 0) a = 0 ∧
      entry (weightTable 0) a (identityIndex 0) = 0 := by
  decide +kernel

/-- For `n = 1`, the diagram of index `identityIndex 1` is an identity of the tables. -/
theorem table_unit_one : identityIndex 1 < 2 ∧ ∀ a < 2,
    entry (productTable 1) (identityIndex 1) a = a ∧
      entry (productTable 1) a (identityIndex 1) = a ∧
      entry (weightTable 1) (identityIndex 1) a = 0 ∧
      entry (weightTable 1) a (identityIndex 1) = 0 := by
  decide +kernel

/-- For `n = 2`, the diagram of index `identityIndex 2` is an identity of the tables. -/
theorem table_unit_two : identityIndex 2 < 15 ∧ ∀ a < 15,
    entry (productTable 2) (identityIndex 2) a = a ∧
      entry (productTable 2) a (identityIndex 2) = a ∧
      entry (weightTable 2) (identityIndex 2) a = 0 ∧
      entry (weightTable 2) a (identityIndex 2) = 0 := by
  decide +kernel

section Small

variable (F : Type*) [Field F] (δ : F)

/-- For `n = 0`, `P_n(δ)` is associative. -/
private theorem isAssociative_zero : IsAssociative (PartitionAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isAssociative_of_diagramTable δ (diagram 0) (stack 0)
    (middleComponents 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; exact table_assoc_zero)

/-- For `n = 0`, `P_n(δ)` is unital. -/
private theorem isUnital_zero : Properties.IsUnital (PartitionAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isUnital_of_diagramTable δ (diagram 0) (stack 0)
    (middleComponents 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (identityIndex 0) (by rw [hd]; exact table_unit_zero.1) (by rw [hd]; exact table_unit_zero.2)

/-- For `n = 0`, `P_n(δ)` is commutative. -/
private theorem isCommutative_zero : IsCommutative (PartitionAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isCommutative_of_diagramTable δ (diagram 0) (stack 0)
    (middleComponents 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; decide +kernel)

/-- For `n = 1`, `P_n(δ)` is associative. -/
private theorem isAssociative_one : IsAssociative (PartitionAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isAssociative_of_diagramTable δ (diagram 1) (stack 1)
    (middleComponents 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; exact table_assoc_one)

/-- For `n = 1`, `P_n(δ)` is unital. -/
private theorem isUnital_one : Properties.IsUnital (PartitionAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isUnital_of_diagramTable δ (diagram 1) (stack 1)
    (middleComponents 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (identityIndex 1) (by rw [hd]; exact table_unit_one.1) (by rw [hd]; exact table_unit_one.2)

/-- For `n = 1`, `P_n(δ)` is commutative. -/
private theorem isCommutative_one : IsCommutative (PartitionAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isCommutative_of_diagramTable δ (diagram 1) (stack 1)
    (middleComponents 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; decide +kernel)

/-- For `n = 2`, `P_n(δ)` is associative. -/
private theorem isAssociative_two : IsAssociative (PartitionAlgebras 2 F δ) := by
  have hd := dim_eq.2.2
  exact isAssociative_of_diagramTable δ (diagram 2) (stack 2)
    (middleComponents 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (by rw [hd]; exact table_assoc_two)

/-- For `n = 2`, `P_n(δ)` is unital. -/
private theorem isUnital_two : Properties.IsUnital (PartitionAlgebras 2 F δ) := by
  have hd := dim_eq.2.2
  exact isUnital_of_diagramTable δ (diagram 2) (stack 2)
    (middleComponents 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (identityIndex 2) (by rw [hd]; exact table_unit_two.1) (by rw [hd]; exact table_unit_two.2)

/-- For `n = 2`, `P_n(δ)` is not commutative. -/
private theorem not_isCommutative_two : ¬IsCommutative (PartitionAlgebras 2 F δ) := by
  have hd := dim_eq.2.2
  exact not_isCommutative_of_diagramTable δ (diagram 2) (stack 2)
    (middleComponents 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two) 0 1
    (by rw [hd]; decide) (by rw [hd]; decide) (by decide +kernel) (by decide +kernel)

end Small

/-- For every `n ≤ 2`, every field `F`, and every `δ ∈ F`, the partition algebra `P_n(δ)` is
associative. -/
theorem isAssociative_of_le {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] (δ : F) :
    IsAssociative (PartitionAlgebras n F δ) := by
  interval_cases n
  · exact isAssociative_zero F δ
  · exact isAssociative_one F δ
  · exact isAssociative_two F δ

/-- For every `n ≤ 2`, every field `F`, and every `δ ∈ F`, the partition algebra `P_n(δ)` is unital.
-/
theorem isUnital_of_le {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] (δ : F) :
    Properties.IsUnital (PartitionAlgebras n F δ) := by
  interval_cases n
  · exact isUnital_zero F δ
  · exact isUnital_one F δ
  · exact isUnital_two F δ

/-- For every `n ≤ 1`, every field `F`, and every `δ ∈ F`, the partition algebra `P_n(δ)` is
commutative. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] (δ : F) :
    IsCommutative (PartitionAlgebras n F δ) := by
  interval_cases n
  · exact isCommutative_zero F δ
  · exact isCommutative_one F δ

/-- For every `n` with `2 ≤ n ≤ 2`, every field `F`, and every `δ ∈ F`, the partition algebra
`P_n(δ)` is not commutative. -/
theorem not_isCommutative_of_le {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 2) (F : Type*) [Field F]
    (δ : F) : ¬IsCommutative (PartitionAlgebras n F δ) := by
  interval_cases n
  · exact not_isCommutative_two F δ

end Catalogue.PartitionAlgebras
