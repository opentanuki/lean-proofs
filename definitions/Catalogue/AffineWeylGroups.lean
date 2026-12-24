import Catalogue.CoxeterGroups
import Catalogue.SplitSimpleLieAlgebras

/-! The affine Weyl groups: O000881 (Affine Weyl groups).

The affine Weyl group of an irreducible reduced root system `Φ` of rank `l` is the Coxeter group of
its extended Dynkin diagram, on the nodes `0, …, l` with `0` the affine node and `1, …, l` the
simple roots in the numbering of `SplitSimpleLieAlgebras.CartanType`. The entry `affineEdge Φ a b`,
for `a < b`, is the order of `s_a s_b`: `3` for a simple bond, `4` for a double bond, `6` for a
triple bond, `2` for no bond, and `0` (infinite) for the two nodes of `Ã_1`. -/

namespace Catalogue

open SplitSimpleLieAlgebras

/-- The order of `s_a s_b`, `a < b`, in the extended Dynkin diagram of `Φ`, with `0` for infinite
order. -/
def LieGroups.affineEdge : CartanType → ℕ → ℕ → ℕ
  | .A l _, a, b =>
    if l = 1 then 0 else if b = a + 1 ∨ (a = 0 ∧ b = l) then 3 else 2
  | .B l _, a, b =>
    if l = 2 then (if b = a + 1 then 4 else 2)
    else if (a = 0 ∧ b = 2) ∨ (1 ≤ a ∧ b = a + 1 ∧ b < l) then 3
    else if a + 1 = l ∧ b = l then 4 else 2
  | .C l _, a, b =>
    if b = a + 1 then (if a = 0 ∨ b = l then 4 else 3) else 2
  | .D l _, a, b =>
    if (a = 0 ∧ b = 2) ∨ (1 ≤ a ∧ b = a + 1 ∧ b + 2 ≤ l) ∨ (a + 2 = l ∧ (b + 1 = l ∨ b = l)) then 3
    else 2
  | .E6, a, b => if (a, b) ∈ [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4), (0, 2)] then 3 else 2
  | .E7, a, b => if (a, b) ∈ [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (2, 4), (0, 1)] then 3 else 2
  | .E8, a, b =>
    if (a, b) ∈ [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4), (0, 8)] then 3 else 2
  | .F4, a, b => if (a, b) = (2, 3) then 4 else if (a, b) ∈ [(0, 1), (1, 2), (3, 4)] then 3 else 2
  | .G2, a, b => if (a, b) = (1, 2) then 6 else if (a, b) = (0, 1) then 3 else 2

theorem LieGroups.affineEdge_ne_one (Φ : CartanType) (a b : ℕ) : LieGroups.affineEdge Φ a b ≠ 1 := by
  cases Φ <;> simp only [LieGroups.affineEdge] <;> split_ifs <;> decide

/-- The Coxeter matrix of the extended Dynkin diagram of `Φ`, on the nodes `0, …, l`. -/
def LieGroups.affineCoxeterMatrix (Φ : CartanType) : CoxeterMatrix (Fin (Φ.rank + 1)) where
  M := Matrix.of fun i j => if i = j then 1 else LieGroups.affineEdge Φ (min i j) (max i j)
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm, min_comm, max_comm]
  diagonal i := by simp
  off_diagonal i j h := by
    simp only [Matrix.of_apply, h, ite_false]
    exact LieGroups.affineEdge_ne_one Φ _ _

/-- The affine Weyl group of `Φ`, the Coxeter group of its extended Dynkin diagram. -/
abbrev AffineWeylGroups (Φ : CartanType) : Type :=
  CoxeterGroups (LieGroups.affineCoxeterMatrix Φ)

end Catalogue
