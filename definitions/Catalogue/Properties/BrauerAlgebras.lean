import Catalogue.BrauerAlgebras
import Catalogue.Properties.Families.DiagramAlgebras

/-! The properties of the Brauer algebras `B_n(δ)` for small `n`, toward the claims of the record
O000259, and their commutativity.

The record asserts that `B_n(δ)` is associative and unital for every `n`. These claims are proved
here for `n ≤ 3` (`isAssociative_of_le`, `isUnital_of_le`), by evaluation: for each such `n` the
tables `productTable n` and `weightTable n` list, for every pair of basis diagrams `d_a` and `d_b`,
the index of the diagram obtained by stacking `d_a` above `d_b` and the number of closed loops,
which `decide` checks against the definition (`stack_table_*`), together with the distinctness of
the diagrams (`diagram_injective`) and the equations of associativity and of the identity between
the tables. The general case rests on the combinatorics of stacking diagrams, which the list-based
definition does not expose, and is not proved here.

The algebra is commutative for `n ≤ 2` (`isCommutative`), and it is not commutative for `n = 3`
(`not_isCommutative_of_le`); that it is not commutative for every larger `n` is not proved here. -/

namespace Catalogue.BrauerAlgebras

open OpenTanuki Properties DiagramAlgebras

/-- The table of products of `B_n(δ)` for small `n`: entry `b` of row `a` is the index of the
diagram obtained by stacking `d_a` above `d_b`. -/
def productTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0]]
  | 2 => [[0, 0, 0],
    [0, 1, 2],
    [0, 2, 1]]
  | 3 => [[0, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 2, 2],
    [0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 0, 2, 2, 0, 1],
    [0, 1, 2, 0, 1, 2, 0, 2, 1, 1, 2, 0, 2, 1, 0],
    [3, 4, 5, 3, 4, 5, 3, 3, 3, 4, 4, 4, 5, 5, 5],
    [3, 4, 5, 3, 4, 5, 3, 4, 5, 4, 3, 5, 5, 3, 4],
    [3, 4, 5, 3, 4, 5, 3, 5, 4, 4, 5, 3, 5, 4, 3],
    [6, 9, 12, 6, 9, 12, 6, 6, 6, 9, 9, 9, 12, 12, 12],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    [3, 4, 5, 0, 1, 2, 6, 8, 7, 9, 11, 10, 12, 14, 13],
    [6, 9, 12, 6, 9, 12, 6, 9, 12, 9, 6, 12, 12, 6, 9],
    [0, 1, 2, 6, 9, 12, 3, 10, 13, 4, 7, 14, 5, 8, 11],
    [3, 4, 5, 6, 9, 12, 0, 11, 14, 1, 8, 13, 2, 7, 10],
    [6, 9, 12, 6, 9, 12, 6, 12, 9, 9, 12, 6, 12, 9, 6],
    [6, 9, 12, 0, 1, 2, 3, 13, 10, 4, 14, 7, 5, 11, 8],
    [6, 9, 12, 3, 4, 5, 0, 14, 11, 1, 13, 8, 2, 10, 7]]
  | _ => []

/-- The table of weights of `B_n(δ)` for small `n`: entry `b` of row `a` is the number of closed
loops when `d_a` is placed above `d_b`, so that `d_a d_b = δ^κ d_c`. -/
def weightTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0]]
  | 2 => [[1, 0, 0],
    [0, 0, 0],
    [0, 0, 0]]
  | 3 => [[0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | _ => []

/-- The entry `b` of row `a` of a table. -/
def entry (t : List (List ℕ)) (a b : ℕ) : ℕ := (t.getD a []).getD b 0

/-- The number of basis diagrams for `n ≤ 3`. -/
theorem dim_eq :
    Nat.doubleFactorial (2 * 0 - 1) = 1 ∧
      Nat.doubleFactorial (2 * 1 - 1) = 1 ∧
      Nat.doubleFactorial (2 * 2 - 1) = 3 ∧
      Nat.doubleFactorial (2 * 3 - 1) = 15 := by
  decide

/-- For `n = 0`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 0`, with the
weight listed in `weightTable 0`. -/
theorem stack_table_zero : ∀ a < 1, ∀ b < 1,
    TemperleyLiebAlgebras.stack 0 (diagram 0 a) (diagram 0 b) = diagram 0 (entry (productTable 0) a b) ∧
      TemperleyLiebAlgebras.loops 0 (diagram 0 a) (diagram 0 b) = entry (weightTable 0) a b ∧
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
theorem stack_table_one : ∀ a < 1, ∀ b < 1,
    TemperleyLiebAlgebras.stack 1 (diagram 1 a) (diagram 1 b) = diagram 1 (entry (productTable 1) a b) ∧
      TemperleyLiebAlgebras.loops 1 (diagram 1 a) (diagram 1 b) = entry (weightTable 1) a b ∧
      entry (productTable 1) a b < 1 := by
  decide +kernel

/-- For `n = 1`, the basis diagrams are distinct. -/
theorem diagram_injective_one : ∀ a < 1, ∀ b < 1, diagram 1 a = diagram 1 b → a = b := by
  decide +kernel

/-- For `n = 1`, the tables satisfy the equations of associativity. -/
theorem table_assoc_one : ∀ a < 1, ∀ b < 1, ∀ c < 1,
    entry (productTable 1) (entry (productTable 1) a b) c =
        entry (productTable 1) a (entry (productTable 1) b c) ∧
      entry (weightTable 1) a b + entry (weightTable 1) (entry (productTable 1) a b) c =
        entry (weightTable 1) b c + entry (weightTable 1) a (entry (productTable 1) b c) := by
  decide +kernel

/-- For `n = 2`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 2`, with the
weight listed in `weightTable 2`. -/
theorem stack_table_two : ∀ a < 3, ∀ b < 3,
    TemperleyLiebAlgebras.stack 2 (diagram 2 a) (diagram 2 b) = diagram 2 (entry (productTable 2) a b) ∧
      TemperleyLiebAlgebras.loops 2 (diagram 2 a) (diagram 2 b) = entry (weightTable 2) a b ∧
      entry (productTable 2) a b < 3 := by
  decide +kernel

/-- For `n = 2`, the basis diagrams are distinct. -/
theorem diagram_injective_two : ∀ a < 3, ∀ b < 3, diagram 2 a = diagram 2 b → a = b := by
  decide +kernel

/-- For `n = 2`, the tables satisfy the equations of associativity. -/
theorem table_assoc_two : ∀ a < 3, ∀ b < 3, ∀ c < 3,
    entry (productTable 2) (entry (productTable 2) a b) c =
        entry (productTable 2) a (entry (productTable 2) b c) ∧
      entry (weightTable 2) a b + entry (weightTable 2) (entry (productTable 2) a b) c =
        entry (weightTable 2) b c + entry (weightTable 2) a (entry (productTable 2) b c) := by
  decide +kernel

/-- For `n = 3`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 3`, with the
weight listed in `weightTable 3`. -/
theorem stack_table_three : ∀ a < 15, ∀ b < 15,
    TemperleyLiebAlgebras.stack 3 (diagram 3 a) (diagram 3 b) = diagram 3 (entry (productTable 3) a b) ∧
      TemperleyLiebAlgebras.loops 3 (diagram 3 a) (diagram 3 b) = entry (weightTable 3) a b ∧
      entry (productTable 3) a b < 15 := by
  decide +kernel

/-- For `n = 3`, the basis diagrams are distinct. -/
theorem diagram_injective_three : ∀ a < 15, ∀ b < 15, diagram 3 a = diagram 3 b → a = b := by
  decide +kernel

/-- For `n = 3`, the tables satisfy the equations of associativity. -/
theorem table_assoc_three : ∀ a < 15, ∀ b < 15, ∀ c < 15,
    entry (productTable 3) (entry (productTable 3) a b) c =
        entry (productTable 3) a (entry (productTable 3) b c) ∧
      entry (weightTable 3) a b + entry (weightTable 3) (entry (productTable 3) a b) c =
        entry (weightTable 3) b c + entry (weightTable 3) a (entry (productTable 3) b c) := by
  decide +kernel

/-- The identity diagram has the index `identityIndex n` for `n ≤ 3`. -/
def identityIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 7
  | _ => 0

/-- For `n = 0`, the diagram of index `identityIndex 0` is an identity of the tables. -/
theorem table_unit_zero : identityIndex 0 < 1 ∧ ∀ a < 1,
    entry (productTable 0) (identityIndex 0) a = a ∧
      entry (productTable 0) a (identityIndex 0) = a ∧
      entry (weightTable 0) (identityIndex 0) a = 0 ∧
      entry (weightTable 0) a (identityIndex 0) = 0 := by
  decide +kernel

/-- For `n = 1`, the diagram of index `identityIndex 1` is an identity of the tables. -/
theorem table_unit_one : identityIndex 1 < 1 ∧ ∀ a < 1,
    entry (productTable 1) (identityIndex 1) a = a ∧
      entry (productTable 1) a (identityIndex 1) = a ∧
      entry (weightTable 1) (identityIndex 1) a = 0 ∧
      entry (weightTable 1) a (identityIndex 1) = 0 := by
  decide +kernel

/-- For `n = 2`, the diagram of index `identityIndex 2` is an identity of the tables. -/
theorem table_unit_two : identityIndex 2 < 3 ∧ ∀ a < 3,
    entry (productTable 2) (identityIndex 2) a = a ∧
      entry (productTable 2) a (identityIndex 2) = a ∧
      entry (weightTable 2) (identityIndex 2) a = 0 ∧
      entry (weightTable 2) a (identityIndex 2) = 0 := by
  decide +kernel

/-- For `n = 3`, the diagram of index `identityIndex 3` is an identity of the tables. -/
theorem table_unit_three : identityIndex 3 < 15 ∧ ∀ a < 15,
    entry (productTable 3) (identityIndex 3) a = a ∧
      entry (productTable 3) a (identityIndex 3) = a ∧
      entry (weightTable 3) (identityIndex 3) a = 0 ∧
      entry (weightTable 3) a (identityIndex 3) = 0 := by
  decide +kernel

section Small

variable (F : Type*) [Field F] (δ : F)

/-- For `n = 0`, `B_n(δ)` is associative. -/
private theorem isAssociative_zero : IsAssociative (BrauerAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isAssociative_of_diagramTable δ (diagram 0) (TemperleyLiebAlgebras.stack 0)
    (TemperleyLiebAlgebras.loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; exact table_assoc_zero)

/-- For `n = 0`, `B_n(δ)` is unital. -/
private theorem isUnital_zero : Properties.IsUnital (BrauerAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isUnital_of_diagramTable δ (diagram 0) (TemperleyLiebAlgebras.stack 0)
    (TemperleyLiebAlgebras.loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (identityIndex 0) (by rw [hd]; exact table_unit_zero.1) (by rw [hd]; exact table_unit_zero.2)

/-- For `n = 0`, `B_n(δ)` is commutative. -/
private theorem isCommutative_zero : IsCommutative (BrauerAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isCommutative_of_diagramTable δ (diagram 0) (TemperleyLiebAlgebras.stack 0)
    (TemperleyLiebAlgebras.loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; decide +kernel)

/-- For `n = 1`, `B_n(δ)` is associative. -/
private theorem isAssociative_one : IsAssociative (BrauerAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isAssociative_of_diagramTable δ (diagram 1) (TemperleyLiebAlgebras.stack 1)
    (TemperleyLiebAlgebras.loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; exact table_assoc_one)

/-- For `n = 1`, `B_n(δ)` is unital. -/
private theorem isUnital_one : Properties.IsUnital (BrauerAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isUnital_of_diagramTable δ (diagram 1) (TemperleyLiebAlgebras.stack 1)
    (TemperleyLiebAlgebras.loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (identityIndex 1) (by rw [hd]; exact table_unit_one.1) (by rw [hd]; exact table_unit_one.2)

/-- For `n = 1`, `B_n(δ)` is commutative. -/
private theorem isCommutative_one : IsCommutative (BrauerAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isCommutative_of_diagramTable δ (diagram 1) (TemperleyLiebAlgebras.stack 1)
    (TemperleyLiebAlgebras.loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; decide +kernel)

/-- For `n = 2`, `B_n(δ)` is associative. -/
private theorem isAssociative_two : IsAssociative (BrauerAlgebras 2 F δ) := by
  have hd := dim_eq.2.2.1
  exact isAssociative_of_diagramTable δ (diagram 2) (TemperleyLiebAlgebras.stack 2)
    (TemperleyLiebAlgebras.loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (by rw [hd]; exact table_assoc_two)

/-- For `n = 2`, `B_n(δ)` is unital. -/
private theorem isUnital_two : Properties.IsUnital (BrauerAlgebras 2 F δ) := by
  have hd := dim_eq.2.2.1
  exact isUnital_of_diagramTable δ (diagram 2) (TemperleyLiebAlgebras.stack 2)
    (TemperleyLiebAlgebras.loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (identityIndex 2) (by rw [hd]; exact table_unit_two.1) (by rw [hd]; exact table_unit_two.2)

/-- For `n = 2`, `B_n(δ)` is commutative. -/
private theorem isCommutative_two : IsCommutative (BrauerAlgebras 2 F δ) := by
  have hd := dim_eq.2.2.1
  exact isCommutative_of_diagramTable δ (diagram 2) (TemperleyLiebAlgebras.stack 2)
    (TemperleyLiebAlgebras.loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (by rw [hd]; decide +kernel)

/-- For `n = 3`, `B_n(δ)` is associative. -/
private theorem isAssociative_three : IsAssociative (BrauerAlgebras 3 F δ) := by
  have hd := dim_eq.2.2.2
  exact isAssociative_of_diagramTable δ (diagram 3) (TemperleyLiebAlgebras.stack 3)
    (TemperleyLiebAlgebras.loops 3)
    (entry (productTable 3)) (entry (weightTable 3)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_three) (by rw [hd]; exact diagram_injective_three)
    (by rw [hd]; exact table_assoc_three)

/-- For `n = 3`, `B_n(δ)` is unital. -/
private theorem isUnital_three : Properties.IsUnital (BrauerAlgebras 3 F δ) := by
  have hd := dim_eq.2.2.2
  exact isUnital_of_diagramTable δ (diagram 3) (TemperleyLiebAlgebras.stack 3)
    (TemperleyLiebAlgebras.loops 3)
    (entry (productTable 3)) (entry (weightTable 3)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_three) (by rw [hd]; exact diagram_injective_three)
    (identityIndex 3) (by rw [hd]; exact table_unit_three.1) (by rw [hd]; exact table_unit_three.2)

/-- For `n = 3`, `B_n(δ)` is not commutative. -/
private theorem not_isCommutative_three : ¬IsCommutative (BrauerAlgebras 3 F δ) := by
  have hd := dim_eq.2.2.2
  exact not_isCommutative_of_diagramTable δ (diagram 3) (TemperleyLiebAlgebras.stack 3)
    (TemperleyLiebAlgebras.loops 3)
    (entry (productTable 3)) (entry (weightTable 3)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_three) (by rw [hd]; exact diagram_injective_three) 0 1
    (by rw [hd]; decide) (by rw [hd]; decide) (by decide +kernel) (by decide +kernel)

end Small

/-- For every `n ≤ 3`, every field `F`, and every `δ ∈ F`, the Brauer algebra `B_n(δ)` is
associative. -/
theorem isAssociative_of_le {n : ℕ} (hn : n ≤ 3) (F : Type*) [Field F] (δ : F) :
    IsAssociative (BrauerAlgebras n F δ) := by
  interval_cases n
  · exact isAssociative_zero F δ
  · exact isAssociative_one F δ
  · exact isAssociative_two F δ
  · exact isAssociative_three F δ

/-- For every `n ≤ 3`, every field `F`, and every `δ ∈ F`, the Brauer algebra `B_n(δ)` is unital. -/
theorem isUnital_of_le {n : ℕ} (hn : n ≤ 3) (F : Type*) [Field F] (δ : F) :
    Properties.IsUnital (BrauerAlgebras n F δ) := by
  interval_cases n
  · exact isUnital_zero F δ
  · exact isUnital_one F δ
  · exact isUnital_two F δ
  · exact isUnital_three F δ

/-- For every `n ≤ 2`, every field `F`, and every `δ ∈ F`, the Brauer algebra `B_n(δ)` is
commutative. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] (δ : F) :
    IsCommutative (BrauerAlgebras n F δ) := by
  interval_cases n
  · exact isCommutative_zero F δ
  · exact isCommutative_one F δ
  · exact isCommutative_two F δ

/-- For every `n` with `3 ≤ n ≤ 3`, every field `F`, and every `δ ∈ F`, the Brauer algebra `B_n(δ)`
is not commutative. -/
theorem not_isCommutative_of_le {n : ℕ} (hn1 : 3 ≤ n) (hn2 : n ≤ 3) (F : Type*) [Field F]
    (δ : F) : ¬IsCommutative (BrauerAlgebras n F δ) := by
  interval_cases n
  · exact not_isCommutative_three F δ

end Catalogue.BrauerAlgebras
