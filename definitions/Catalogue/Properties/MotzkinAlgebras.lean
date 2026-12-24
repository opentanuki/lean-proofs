import Catalogue.MotzkinAlgebras
import Catalogue.Properties.Families.DiagramAlgebras

/-! The properties of the Motzkin algebras `M_n(x)` for small `n`, toward the claims of the record
O000258, and their commutativity.

The record asserts that `M_n(x)` is associative and unital for every `n`. These claims are proved
here for `n ≤ 2` (`isAssociative_of_le`, `isUnital_of_le`), by evaluation: for each such `n` the
tables `productTable n` and `weightTable n` list, for every pair of basis diagrams `d_a` and `d_b`,
the index of the diagram obtained by stacking `d_a` above `d_b` and the number of closed loops,
which `decide` checks against the definition (`stack_table_*`), together with the distinctness of
the diagrams (`diagram_injective`) and the equations of associativity and of the identity between
the tables. The general case rests on the combinatorics of stacking diagrams, which the list-based
definition does not expose, and is not proved here.

The algebra is commutative for `n ≤ 1` (`isCommutative`), and it is not commutative for `n = 2`
(`not_isCommutative_of_le`); that it is not commutative for every larger `n` is not proved here. -/

namespace Catalogue.MotzkinAlgebras

open OpenTanuki Properties DiagramAlgebras

/-- The table of products of `M_n(x)` for small `n`: entry `b` of row `a` is the index of the
diagram obtained by stacking `d_a` above `d_b`. -/
def productTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0, 1],
    [1, 1]]
  | 2 => [[0, 1, 2, 3, 4, 5, 6, 7, 8],
    [1, 1, 2, 7, 8, 8, 8, 7, 8],
    [2, 8, 8, 7, 8, 1, 2, 7, 8],
    [3, 4, 4, 3, 4, 4, 4, 3, 4],
    [4, 4, 4, 3, 4, 4, 4, 3, 4],
    [5, 5, 6, 7, 8, 8, 8, 7, 8],
    [6, 8, 8, 7, 8, 5, 6, 7, 8],
    [7, 8, 8, 7, 8, 8, 8, 7, 8],
    [8, 8, 8, 7, 8, 8, 8, 7, 8]]
  | _ => []

/-- The table of weights of `M_n(x)` for small `n`: entry `b` of row `a` is the number of closed
loops when `d_a` is placed above `d_b`, so that `d_a d_b = x^κ d_c`. -/
def weightTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0, 0],
    [0, 0]]
  | 2 => [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | _ => []

/-- The entry `b` of row `a` of a table. -/
def entry (t : List (List ℕ)) (a b : ℕ) : ℕ := (t.getD a []).getD b 0

/-- The number of basis diagrams for `n ≤ 2`. -/
theorem dim_eq :
    motzkinNumber (2 * 0) = 1 ∧
      motzkinNumber (2 * 1) = 2 ∧
      motzkinNumber (2 * 2) = 9 := by
  simp only [← length_words]
  decide +kernel

/-- For `n = 0`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 0`, with the
weight listed in `weightTable 0`. -/
theorem stack_table_zero : ∀ a < 1, ∀ b < 1,
    stack 0 (diagram 0 a) (diagram 0 b) = diagram 0 (entry (productTable 0) a b) ∧
      loops 0 (diagram 0 a) (diagram 0 b) = entry (weightTable 0) a b ∧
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
      loops 1 (diagram 1 a) (diagram 1 b) = entry (weightTable 1) a b ∧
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
theorem stack_table_two : ∀ a < 9, ∀ b < 9,
    stack 2 (diagram 2 a) (diagram 2 b) = diagram 2 (entry (productTable 2) a b) ∧
      loops 2 (diagram 2 a) (diagram 2 b) = entry (weightTable 2) a b ∧
      entry (productTable 2) a b < 9 := by
  decide +kernel

/-- For `n = 2`, the basis diagrams are distinct. -/
theorem diagram_injective_two : ∀ a < 9, ∀ b < 9, diagram 2 a = diagram 2 b → a = b := by
  decide +kernel

/-- For `n = 2`, the tables satisfy the equations of associativity. -/
theorem table_assoc_two : ∀ a < 9, ∀ b < 9, ∀ c < 9,
    entry (productTable 2) (entry (productTable 2) a b) c =
        entry (productTable 2) a (entry (productTable 2) b c) ∧
      entry (weightTable 2) a b + entry (weightTable 2) (entry (productTable 2) a b) c =
        entry (weightTable 2) b c + entry (weightTable 2) a (entry (productTable 2) b c) := by
  decide +kernel

/-- The identity diagram has the index `identityIndex n` for `n ≤ 2`. -/
def identityIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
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
theorem table_unit_two : identityIndex 2 < 9 ∧ ∀ a < 9,
    entry (productTable 2) (identityIndex 2) a = a ∧
      entry (productTable 2) a (identityIndex 2) = a ∧
      entry (weightTable 2) (identityIndex 2) a = 0 ∧
      entry (weightTable 2) a (identityIndex 2) = 0 := by
  decide +kernel

section Small

variable (F : Type*) [Field F] (x : F)

/-- For `n = 0`, `M_n(x)` is associative. -/
private theorem isAssociative_zero : IsAssociative (MotzkinAlgebras 0 F x) := by
  have hd := dim_eq.1
  exact isAssociative_of_diagramTable x (diagram 0) (stack 0)
    (loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; exact table_assoc_zero)

/-- For `n = 0`, `M_n(x)` is unital. -/
private theorem isUnital_zero : Properties.IsUnital (MotzkinAlgebras 0 F x) := by
  have hd := dim_eq.1
  exact isUnital_of_diagramTable x (diagram 0) (stack 0)
    (loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (identityIndex 0) (by rw [hd]; exact table_unit_zero.1) (by rw [hd]; exact table_unit_zero.2)

/-- For `n = 0`, `M_n(x)` is commutative. -/
private theorem isCommutative_zero : IsCommutative (MotzkinAlgebras 0 F x) := by
  have hd := dim_eq.1
  exact isCommutative_of_diagramTable x (diagram 0) (stack 0)
    (loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; decide +kernel)

/-- For `n = 1`, `M_n(x)` is associative. -/
private theorem isAssociative_one : IsAssociative (MotzkinAlgebras 1 F x) := by
  have hd := dim_eq.2.1
  exact isAssociative_of_diagramTable x (diagram 1) (stack 1)
    (loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; exact table_assoc_one)

/-- For `n = 1`, `M_n(x)` is unital. -/
private theorem isUnital_one : Properties.IsUnital (MotzkinAlgebras 1 F x) := by
  have hd := dim_eq.2.1
  exact isUnital_of_diagramTable x (diagram 1) (stack 1)
    (loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (identityIndex 1) (by rw [hd]; exact table_unit_one.1) (by rw [hd]; exact table_unit_one.2)

/-- For `n = 1`, `M_n(x)` is commutative. -/
private theorem isCommutative_one : IsCommutative (MotzkinAlgebras 1 F x) := by
  have hd := dim_eq.2.1
  exact isCommutative_of_diagramTable x (diagram 1) (stack 1)
    (loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; decide +kernel)

/-- For `n = 2`, `M_n(x)` is associative. -/
private theorem isAssociative_two : IsAssociative (MotzkinAlgebras 2 F x) := by
  have hd := dim_eq.2.2
  exact isAssociative_of_diagramTable x (diagram 2) (stack 2)
    (loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (by rw [hd]; exact table_assoc_two)

/-- For `n = 2`, `M_n(x)` is unital. -/
private theorem isUnital_two : Properties.IsUnital (MotzkinAlgebras 2 F x) := by
  have hd := dim_eq.2.2
  exact isUnital_of_diagramTable x (diagram 2) (stack 2)
    (loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (identityIndex 2) (by rw [hd]; exact table_unit_two.1) (by rw [hd]; exact table_unit_two.2)

/-- For `n = 2`, `M_n(x)` is not commutative. -/
private theorem not_isCommutative_two : ¬IsCommutative (MotzkinAlgebras 2 F x) := by
  have hd := dim_eq.2.2
  exact not_isCommutative_of_diagramTable x (diagram 2) (stack 2)
    (loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two) 1 2
    (by rw [hd]; decide) (by rw [hd]; decide) (by decide +kernel) (by decide +kernel)

end Small

/-- For every `n ≤ 2`, every field `F`, and every `x ∈ F`, the Motzkin algebra `M_n(x)` is
associative. -/
theorem isAssociative_of_le {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] (x : F) :
    IsAssociative (MotzkinAlgebras n F x) := by
  interval_cases n
  · exact isAssociative_zero F x
  · exact isAssociative_one F x
  · exact isAssociative_two F x

/-- For every `n ≤ 2`, every field `F`, and every `x ∈ F`, the Motzkin algebra `M_n(x)` is unital.
-/
theorem isUnital_of_le {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] (x : F) :
    Properties.IsUnital (MotzkinAlgebras n F x) := by
  interval_cases n
  · exact isUnital_zero F x
  · exact isUnital_one F x
  · exact isUnital_two F x

/-- For every `n ≤ 1`, every field `F`, and every `x ∈ F`, the Motzkin algebra `M_n(x)` is
commutative. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] (x : F) :
    IsCommutative (MotzkinAlgebras n F x) := by
  interval_cases n
  · exact isCommutative_zero F x
  · exact isCommutative_one F x

/-- For every `n` with `2 ≤ n ≤ 2`, every field `F`, and every `x ∈ F`, the Motzkin algebra `M_n(x)`
is not commutative. -/
theorem not_isCommutative_of_le {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 2) (F : Type*) [Field F]
    (x : F) : ¬IsCommutative (MotzkinAlgebras n F x) := by
  interval_cases n
  · exact not_isCommutative_two F x

end Catalogue.MotzkinAlgebras
