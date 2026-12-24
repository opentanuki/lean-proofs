import OpenTanuki.AlgebraicGroups.Triangular
import Catalogue.HeisenbergLieAlgebras

/-! The catalogue's Heisenberg Lie algebra `𝔥_{2m+1}(F)` in its basis
`x_1, …, x_m, y_1, …, y_m, z` is the Lie algebra of the Heisenberg group of degree `m + 2`, with
`x_i ↦ E_{0,i}`, `y_i ↦ E_{i,m+1}`, and `z ↦ E_{0,m+1}`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace MatrixAlgGroup

open Catalogue

variable {m : ℕ}

private theorem heisenberg_commutator (F : Type*) [Field F] (a b : Fin (2 * m + 1)) :
    ∑ c, HeisenbergLieAlgebras.tensor m F a b c • heisenbergMatrix F m c =
      heisenbergMatrix F m a * heisenbergMatrix F m b -
        heisenbergMatrix F m b * heisenbergMatrix F m a := by
  rw [heisenbergMatrix_mul, heisenbergMatrix_mul,
    Finset.sum_eq_single (⟨2 * m, by omega⟩ : Fin (2 * m + 1))]
  · simp only [HeisenbergLieAlgebras.tensor, true_and]
    by_cases hab : (a : ℕ) < m ∧ (b : ℕ) = a + m
    · have hba : ¬((b : ℕ) < m ∧ (a : ℕ) = b + m) := by omega
      rw [ite_eq_left hab, ite_eq_left hab, ite_eq_right hba, one_smul, sub_zero]
    · by_cases hba : (b : ℕ) < m ∧ (a : ℕ) = b + m
      · rw [ite_eq_right hab, ite_eq_left hba, ite_eq_right hab, ite_eq_left hba, zero_sub, neg_one_smul]
      · rw [ite_eq_right hab, ite_eq_right hba, ite_eq_right hab, ite_eq_right hba, zero_smul, sub_zero]
  · intro c _ hc
    have hc' : (c : ℕ) ≠ 2 * m := fun h => hc (Fin.ext h)
    simp only [HeisenbergLieAlgebras.tensor, hc', false_and, ite_false, zero_smul]
  · simp

/-- The catalogue's Heisenberg Lie algebra `𝔥_{2m+1}(F)` in its basis
`x_1, …, x_m, y_1, …, y_m, z` is the Lie algebra of the Heisenberg group, with `x_i ↦ E_{0,i}`,
`y_i ↦ E_{i,m+1}`, and `z ↦ E_{0,m+1}`. -/
noncomputable def heisenbergLieEquiv (m : ℕ) (F : Type u) [Field F] :
    HeisenbergLieAlgebras m F ≃ₗ⁅F⁆ (heisenberg.{u, u} F m).lieAlgebra F :=
  lieEquivOfCommutators (HeisenbergLieAlgebras.mul_self m F) (HeisenbergLieAlgebras.leibniz m F)
    _ (heisenbergMatrix F m) (heisenberg_commutator F)
    (linearIndependent_of_entries _ (heisenbergPos m) (heisenberg_entries F))
    (heisenberg_hmem F) (heisenberg_hspan F)

/-- The isomorphism `heisenbergLieEquiv` sends the `k`-th basis element to its matrix unit. -/
theorem heisenbergLieEquiv_basis (m : ℕ) (F : Type u) [Field F] (k : Fin (2 * m + 1)) :
    ((heisenbergLieEquiv m F (HeisenbergLieAlgebras.basis m F k) :
      (heisenberg.{u, u} F m).lieAlgebra F) : Matrix (Fin (m + 2)) (Fin (m + 2)) F) =
        heisenbergMatrix F m k :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of the Heisenberg group of degree `m + 2` over `F` is `𝔥_{2m+1}(F)`. -/
noncomputable def lieAlgebraEquiv_heisenberg (m : ℕ) (F : Type u) [Field F] :
    (heisenberg.{u, u} F m).lieAlgebra F ≃ₗ⁅F⁆ HeisenbergLieAlgebras m F :=
  (heisenbergLieEquiv m F).symm


end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
