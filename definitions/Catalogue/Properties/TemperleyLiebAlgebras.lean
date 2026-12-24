import Catalogue.TemperleyLiebAlgebras
import Catalogue.Properties.Families.DiagramAlgebras

/-! The properties of the Temperley-Lieb algebras `TL_n(δ)` for small `n`, toward the claims of the
record O000257, and their commutativity.

The record asserts that `TL_n(δ)` is associative and unital for every `n`. These claims are proved
here for `n ≤ 4` (`isAssociative_of_le`, `isUnital_of_le`), by evaluation: for each such `n` the
tables `productTable n` and `weightTable n` list, for every pair of basis diagrams `d_a` and `d_b`,
the index of the diagram obtained by stacking `d_a` above `d_b` and the number of closed loops,
which `decide` checks against the definition (`stack_table_*`), together with the distinctness of
the diagrams (`diagram_injective`) and the equations of associativity and of the identity between
the tables. The general case rests on the combinatorics of stacking diagrams, which the list-based
definition does not expose, and is not proved here.

The algebra is commutative for `n ≤ 2` (`isCommutative`), and it is not commutative for `3 ≤ n ≤ 4`
(`not_isCommutative_of_le`); that it is not commutative for every larger `n` is not proved here. -/

namespace Catalogue.TemperleyLiebAlgebras

open OpenTanuki Properties DiagramAlgebras

/-- The table of products of `TL_n(δ)` for small `n`: entry `b` of row `a` is the index of the
diagram obtained by stacking `d_a` above `d_b`. -/
def productTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0]]
  | 2 => [[0, 1],
    [1, 1]]
  | 3 => [[0, 1, 2, 3, 4],
    [1, 1, 2, 1, 2],
    [2, 1, 2, 1, 2],
    [3, 3, 4, 3, 4],
    [4, 3, 4, 3, 4]]
  | 4 => [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
    [1, 1, 2, 3, 1, 2, 3, 12, 13, 13, 12, 13, 12, 13],
    [2, 1, 2, 3, 1, 2, 3, 12, 13, 1, 2, 3, 12, 13],
    [3, 13, 12, 13, 1, 2, 3, 12, 13, 1, 2, 3, 12, 13],
    [4, 4, 5, 6, 4, 5, 6, 7, 8, 8, 7, 8, 7, 8],
    [5, 4, 5, 6, 4, 5, 6, 7, 8, 4, 5, 6, 7, 8],
    [6, 8, 7, 8, 4, 5, 6, 7, 8, 4, 5, 6, 7, 8],
    [7, 8, 7, 8, 8, 7, 8, 7, 8, 8, 7, 8, 7, 8],
    [8, 8, 7, 8, 8, 7, 8, 7, 8, 8, 7, 8, 7, 8],
    [9, 9, 10, 11, 9, 10, 11, 12, 13, 13, 12, 13, 12, 13],
    [10, 9, 10, 11, 9, 10, 11, 12, 13, 9, 10, 11, 12, 13],
    [11, 13, 12, 13, 9, 10, 11, 12, 13, 9, 10, 11, 12, 13],
    [12, 13, 12, 13, 13, 12, 13, 12, 13, 13, 12, 13, 12, 13],
    [13, 13, 12, 13, 13, 12, 13, 12, 13, 13, 12, 13, 12, 13]]
  | _ => []

/-- The table of weights of `TL_n(δ)` for small `n`: entry `b` of row `a` is the number of closed
loops when `d_a` is placed above `d_b`, so that `d_a d_b = δ^κ d_c`. -/
def weightTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | 1 => [[0]]
  | 2 => [[0, 0],
    [0, 1]]
  | 3 => [[0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0],
    [0, 0, 0, 1, 1],
    [0, 1, 1, 0, 0],
    [0, 0, 0, 1, 1]]
  | 4 => [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, 1, 1, 2, 2, 0, 0, 0, 1, 1],
    [0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2],
    [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, 1, 1, 2, 2, 0, 0, 0, 1, 1],
    [0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2]]
  | _ => []

/-- The entry `b` of row `a` of a table. -/
def entry (t : List (List ℕ)) (a b : ℕ) : ℕ := (t.getD a []).getD b 0

/-- The number of basis diagrams for `n ≤ 4`. -/
theorem dim_eq :
    catalan 0 = 1 ∧
      catalan 1 = 1 ∧
      catalan 2 = 2 ∧
      catalan 3 = 5 ∧
      catalan 4 = 14 := by
  simp only [← length_dyckWords]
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
theorem stack_table_one : ∀ a < 1, ∀ b < 1,
    stack 1 (diagram 1 a) (diagram 1 b) = diagram 1 (entry (productTable 1) a b) ∧
      loops 1 (diagram 1 a) (diagram 1 b) = entry (weightTable 1) a b ∧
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
theorem stack_table_two : ∀ a < 2, ∀ b < 2,
    stack 2 (diagram 2 a) (diagram 2 b) = diagram 2 (entry (productTable 2) a b) ∧
      loops 2 (diagram 2 a) (diagram 2 b) = entry (weightTable 2) a b ∧
      entry (productTable 2) a b < 2 := by
  decide +kernel

/-- For `n = 2`, the basis diagrams are distinct. -/
theorem diagram_injective_two : ∀ a < 2, ∀ b < 2, diagram 2 a = diagram 2 b → a = b := by
  decide +kernel

/-- For `n = 2`, the tables satisfy the equations of associativity. -/
theorem table_assoc_two : ∀ a < 2, ∀ b < 2, ∀ c < 2,
    entry (productTable 2) (entry (productTable 2) a b) c =
        entry (productTable 2) a (entry (productTable 2) b c) ∧
      entry (weightTable 2) a b + entry (weightTable 2) (entry (productTable 2) a b) c =
        entry (weightTable 2) b c + entry (weightTable 2) a (entry (productTable 2) b c) := by
  decide +kernel

/-- For `n = 3`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 3`, with the
weight listed in `weightTable 3`. -/
theorem stack_table_three : ∀ a < 5, ∀ b < 5,
    stack 3 (diagram 3 a) (diagram 3 b) = diagram 3 (entry (productTable 3) a b) ∧
      loops 3 (diagram 3 a) (diagram 3 b) = entry (weightTable 3) a b ∧
      entry (productTable 3) a b < 5 := by
  decide +kernel

/-- For `n = 3`, the basis diagrams are distinct. -/
theorem diagram_injective_three : ∀ a < 5, ∀ b < 5, diagram 3 a = diagram 3 b → a = b := by
  decide +kernel

/-- For `n = 3`, the tables satisfy the equations of associativity. -/
theorem table_assoc_three : ∀ a < 5, ∀ b < 5, ∀ c < 5,
    entry (productTable 3) (entry (productTable 3) a b) c =
        entry (productTable 3) a (entry (productTable 3) b c) ∧
      entry (weightTable 3) a b + entry (weightTable 3) (entry (productTable 3) a b) c =
        entry (weightTable 3) b c + entry (weightTable 3) a (entry (productTable 3) b c) := by
  decide +kernel

/-- For `n = 4`, stacking `d_a` above `d_b` gives the diagram listed in `productTable 4`, with the
weight listed in `weightTable 4`. -/
theorem stack_table_four : ∀ a < 14, ∀ b < 14,
    stack 4 (diagram 4 a) (diagram 4 b) = diagram 4 (entry (productTable 4) a b) ∧
      loops 4 (diagram 4 a) (diagram 4 b) = entry (weightTable 4) a b ∧
      entry (productTable 4) a b < 14 := by
  decide +kernel

/-- For `n = 4`, the basis diagrams are distinct. -/
theorem diagram_injective_four : ∀ a < 14, ∀ b < 14, diagram 4 a = diagram 4 b → a = b := by
  decide +kernel

/-- For `n = 4`, the tables satisfy the equations of associativity. -/
theorem table_assoc_four : ∀ a < 14, ∀ b < 14, ∀ c < 14,
    entry (productTable 4) (entry (productTable 4) a b) c =
        entry (productTable 4) a (entry (productTable 4) b c) ∧
      entry (weightTable 4) a b + entry (weightTable 4) (entry (productTable 4) a b) c =
        entry (weightTable 4) b c + entry (weightTable 4) a (entry (productTable 4) b c) := by
  decide +kernel

/-- The identity diagram has the index `identityIndex n` for `n ≤ 4`. -/
def identityIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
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
theorem table_unit_two : identityIndex 2 < 2 ∧ ∀ a < 2,
    entry (productTable 2) (identityIndex 2) a = a ∧
      entry (productTable 2) a (identityIndex 2) = a ∧
      entry (weightTable 2) (identityIndex 2) a = 0 ∧
      entry (weightTable 2) a (identityIndex 2) = 0 := by
  decide +kernel

/-- For `n = 3`, the diagram of index `identityIndex 3` is an identity of the tables. -/
theorem table_unit_three : identityIndex 3 < 5 ∧ ∀ a < 5,
    entry (productTable 3) (identityIndex 3) a = a ∧
      entry (productTable 3) a (identityIndex 3) = a ∧
      entry (weightTable 3) (identityIndex 3) a = 0 ∧
      entry (weightTable 3) a (identityIndex 3) = 0 := by
  decide +kernel

/-- For `n = 4`, the diagram of index `identityIndex 4` is an identity of the tables. -/
theorem table_unit_four : identityIndex 4 < 14 ∧ ∀ a < 14,
    entry (productTable 4) (identityIndex 4) a = a ∧
      entry (productTable 4) a (identityIndex 4) = a ∧
      entry (weightTable 4) (identityIndex 4) a = 0 ∧
      entry (weightTable 4) a (identityIndex 4) = 0 := by
  decide +kernel

section Small

variable (F : Type*) [Field F] (δ : F)

/-- For `n = 0`, `TL_n(δ)` is associative. -/
private theorem isAssociative_zero : IsAssociative (TemperleyLiebAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isAssociative_of_diagramTable δ (diagram 0) (stack 0)
    (loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; exact table_assoc_zero)

/-- For `n = 0`, `TL_n(δ)` is unital. -/
private theorem isUnital_zero : Properties.IsUnital (TemperleyLiebAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isUnital_of_diagramTable δ (diagram 0) (stack 0)
    (loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (identityIndex 0) (by rw [hd]; exact table_unit_zero.1) (by rw [hd]; exact table_unit_zero.2)

/-- For `n = 0`, `TL_n(δ)` is commutative. -/
private theorem isCommutative_zero : IsCommutative (TemperleyLiebAlgebras 0 F δ) := by
  have hd := dim_eq.1
  exact isCommutative_of_diagramTable δ (diagram 0) (stack 0)
    (loops 0)
    (entry (productTable 0)) (entry (weightTable 0)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_zero) (by rw [hd]; exact diagram_injective_zero)
    (by rw [hd]; decide +kernel)

/-- For `n = 1`, `TL_n(δ)` is associative. -/
private theorem isAssociative_one : IsAssociative (TemperleyLiebAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isAssociative_of_diagramTable δ (diagram 1) (stack 1)
    (loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; exact table_assoc_one)

/-- For `n = 1`, `TL_n(δ)` is unital. -/
private theorem isUnital_one : Properties.IsUnital (TemperleyLiebAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isUnital_of_diagramTable δ (diagram 1) (stack 1)
    (loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (identityIndex 1) (by rw [hd]; exact table_unit_one.1) (by rw [hd]; exact table_unit_one.2)

/-- For `n = 1`, `TL_n(δ)` is commutative. -/
private theorem isCommutative_one : IsCommutative (TemperleyLiebAlgebras 1 F δ) := by
  have hd := dim_eq.2.1
  exact isCommutative_of_diagramTable δ (diagram 1) (stack 1)
    (loops 1)
    (entry (productTable 1)) (entry (weightTable 1)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_one) (by rw [hd]; exact diagram_injective_one)
    (by rw [hd]; decide +kernel)

/-- For `n = 2`, `TL_n(δ)` is associative. -/
private theorem isAssociative_two : IsAssociative (TemperleyLiebAlgebras 2 F δ) := by
  have hd := dim_eq.2.2.1
  exact isAssociative_of_diagramTable δ (diagram 2) (stack 2)
    (loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (by rw [hd]; exact table_assoc_two)

/-- For `n = 2`, `TL_n(δ)` is unital. -/
private theorem isUnital_two : Properties.IsUnital (TemperleyLiebAlgebras 2 F δ) := by
  have hd := dim_eq.2.2.1
  exact isUnital_of_diagramTable δ (diagram 2) (stack 2)
    (loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (identityIndex 2) (by rw [hd]; exact table_unit_two.1) (by rw [hd]; exact table_unit_two.2)

/-- For `n = 2`, `TL_n(δ)` is commutative. -/
private theorem isCommutative_two : IsCommutative (TemperleyLiebAlgebras 2 F δ) := by
  have hd := dim_eq.2.2.1
  exact isCommutative_of_diagramTable δ (diagram 2) (stack 2)
    (loops 2)
    (entry (productTable 2)) (entry (weightTable 2)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_two) (by rw [hd]; exact diagram_injective_two)
    (by rw [hd]; decide +kernel)

/-- For `n = 3`, `TL_n(δ)` is associative. -/
private theorem isAssociative_three : IsAssociative (TemperleyLiebAlgebras 3 F δ) := by
  have hd := dim_eq.2.2.2.1
  exact isAssociative_of_diagramTable δ (diagram 3) (stack 3)
    (loops 3)
    (entry (productTable 3)) (entry (weightTable 3)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_three) (by rw [hd]; exact diagram_injective_three)
    (by rw [hd]; exact table_assoc_three)

/-- For `n = 3`, `TL_n(δ)` is unital. -/
private theorem isUnital_three : Properties.IsUnital (TemperleyLiebAlgebras 3 F δ) := by
  have hd := dim_eq.2.2.2.1
  exact isUnital_of_diagramTable δ (diagram 3) (stack 3)
    (loops 3)
    (entry (productTable 3)) (entry (weightTable 3)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_three) (by rw [hd]; exact diagram_injective_three)
    (identityIndex 3) (by rw [hd]; exact table_unit_three.1) (by rw [hd]; exact table_unit_three.2)

/-- For `n = 3`, `TL_n(δ)` is not commutative. -/
private theorem not_isCommutative_three : ¬IsCommutative (TemperleyLiebAlgebras 3 F δ) := by
  have hd := dim_eq.2.2.2.1
  exact not_isCommutative_of_diagramTable δ (diagram 3) (stack 3)
    (loops 3)
    (entry (productTable 3)) (entry (weightTable 3)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_three) (by rw [hd]; exact diagram_injective_three) 1 3
    (by rw [hd]; decide) (by rw [hd]; decide) (by decide +kernel) (by decide +kernel)

/-- For `n = 4`, `TL_n(δ)` is associative. -/
private theorem isAssociative_four : IsAssociative (TemperleyLiebAlgebras 4 F δ) := by
  have hd := dim_eq.2.2.2.2
  exact isAssociative_of_diagramTable δ (diagram 4) (stack 4)
    (loops 4)
    (entry (productTable 4)) (entry (weightTable 4)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_four) (by rw [hd]; exact diagram_injective_four)
    (by rw [hd]; exact table_assoc_four)

/-- For `n = 4`, `TL_n(δ)` is unital. -/
private theorem isUnital_four : Properties.IsUnital (TemperleyLiebAlgebras 4 F δ) := by
  have hd := dim_eq.2.2.2.2
  exact isUnital_of_diagramTable δ (diagram 4) (stack 4)
    (loops 4)
    (entry (productTable 4)) (entry (weightTable 4)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_four) (by rw [hd]; exact diagram_injective_four)
    (identityIndex 4) (by rw [hd]; exact table_unit_four.1) (by rw [hd]; exact table_unit_four.2)

/-- For `n = 4`, `TL_n(δ)` is not commutative. -/
private theorem not_isCommutative_four : ¬IsCommutative (TemperleyLiebAlgebras 4 F δ) := by
  have hd := dim_eq.2.2.2.2
  exact not_isCommutative_of_diagramTable δ (diagram 4) (stack 4)
    (loops 4)
    (entry (productTable 4)) (entry (weightTable 4)) (fun _ _ _ => rfl)
    (by rw [hd]; exact stack_table_four) (by rw [hd]; exact diagram_injective_four) 1 4
    (by rw [hd]; decide) (by rw [hd]; decide) (by decide +kernel) (by decide +kernel)

end Small

/-- For every `n ≤ 4`, every field `F`, and every `δ ∈ F`, the Temperley-Lieb algebra `TL_n(δ)` is
associative. -/
theorem isAssociative_of_le {n : ℕ} (hn : n ≤ 4) (F : Type*) [Field F] (δ : F) :
    IsAssociative (TemperleyLiebAlgebras n F δ) := by
  interval_cases n
  · exact isAssociative_zero F δ
  · exact isAssociative_one F δ
  · exact isAssociative_two F δ
  · exact isAssociative_three F δ
  · exact isAssociative_four F δ

/-- For every `n ≤ 4`, every field `F`, and every `δ ∈ F`, the Temperley-Lieb algebra `TL_n(δ)` is
unital. -/
theorem isUnital_of_le {n : ℕ} (hn : n ≤ 4) (F : Type*) [Field F] (δ : F) :
    Properties.IsUnital (TemperleyLiebAlgebras n F δ) := by
  interval_cases n
  · exact isUnital_zero F δ
  · exact isUnital_one F δ
  · exact isUnital_two F δ
  · exact isUnital_three F δ
  · exact isUnital_four F δ

/-- For every `n ≤ 2`, every field `F`, and every `δ ∈ F`, the Temperley-Lieb algebra `TL_n(δ)` is
commutative. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] (δ : F) :
    IsCommutative (TemperleyLiebAlgebras n F δ) := by
  interval_cases n
  · exact isCommutative_zero F δ
  · exact isCommutative_one F δ
  · exact isCommutative_two F δ

/-- For every `n` with `3 ≤ n ≤ 4`, every field `F`, and every `δ ∈ F`, the Temperley-Lieb algebra
`TL_n(δ)` is not commutative. -/
theorem not_isCommutative_of_le {n : ℕ} (hn1 : 3 ≤ n) (hn2 : n ≤ 4) (F : Type*) [Field F]
    (δ : F) : ¬IsCommutative (TemperleyLiebAlgebras n F δ) := by
  interval_cases n
  · exact not_isCommutative_three F δ
  · exact not_isCommutative_four F δ

end Catalogue.TemperleyLiebAlgebras
