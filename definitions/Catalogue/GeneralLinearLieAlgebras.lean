import Catalogue.MatrixAlgebras
import Catalogue.Support.CliffordLie

/-! The general linear Lie algebras `gl_n(R)`: O000320 (General linear Lie algebras).

The Lie algebra `gl_n(R)` is given by its structure constants in the basis of matrix units
`E_11, E_12, …, E_nn` ordered by rows, so that its product is its bracket: the basis element with
index `n i + j` (from `0`) is `E_{i+1, j+1}`, as in the basis `MatrixAlgebras.basis` of the matrix
algebra. The structure constants express the commutators of the matrix units
(`GeneralLinearLieAlgebras.tensor_commutator`), so the map to `M_n(R)` that sends the basis element
`n i + j` to `E_{i+1, j+1}` carries the bracket to the commutator `XY - YX`, which makes `gl_n(R)` a
Lie algebra over `R`. The record takes `n ≥ 1`; the definition also covers `n = 0`. -/

namespace Catalogue

open OpenTanuki Finset Module

/-- The structure constants of `gl_n(R)` in the basis of matrix units ordered by rows:
`[E_ij, E_kl] := δ_jk E_il - δ_li E_kj`, where the matrix unit `E_ij` has the index
`finProdFinEquiv (i, j) = n i + j`. -/
def GeneralLinearLieAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor (n * n) (n * n) (n * n) R :=
  fun a b c =>
    let ij := finProdFinEquiv.symm a
    let kl := finProdFinEquiv.symm b
    let rs := finProdFinEquiv.symm c
    (if ij.2 = kl.1 ∧ rs = (ij.1, kl.2) then 1 else 0) -
      (if kl.2 = ij.1 ∧ rs = (kl.1, ij.2) then 1 else 0)

/-- The general linear Lie algebra `gl_n(R)` of `n × n` matrices over a commutative ring `R`: the
free `R`-module with basis `E_11, E_12, …, E_nn` and the bracket
`[E_ij, E_kl] := δ_jk E_il - δ_li E_kj`, the commutator of matrices, as product. -/
abbrev GeneralLinearLieAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (GeneralLinearLieAlgebras.tensor n R)

/-- The basis `E_11, E_12, …, E_nn` of `gl_n(R)` ordered by rows: the element with index `n i + j`
is `E_{i+1, j+1}`. -/
noncomputable def GeneralLinearLieAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (n * n)) R (GeneralLinearLieAlgebras n R) :=
  StructAlg.basis

namespace GeneralLinearLieAlgebras

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The structure constants express the commutators of the matrix units:
`∑ c, T a b c • E_c = E_a E_b - E_b E_a`. -/
theorem tensor_commutator (a b : Fin (n * n)) :
    ∑ c, tensor n R a b c • MatrixAlgebras.basis n R c =
      MatrixAlgebras.basis n R a * MatrixAlgebras.basis n R b -
        MatrixAlgebras.basis n R b * MatrixAlgebras.basis n R a := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [MatrixAlgebras.basis_apply, tensor, Equiv.symm_apply_apply, sub_smul,
    sum_sub_distrib, ite_smul, one_smul, zero_smul]
  have h1 : ∀ (P : Prop) [Decidable P] (u v : Fin n),
      (∑ r : Fin n, ∑ s : Fin n, if P ∧ (r, s) = (u, v) then Matrix.single r s (1 : R) else 0) =
        if P then Matrix.single u v 1 else 0 := by
    intro P _ u v
    by_cases hP : P
    · rw [Finset.sum_eq_single u (fun r _ hr => Finset.sum_eq_zero fun s _ => by simp [hr])
        (by simp), Finset.sum_eq_single v (fun s _ hs => by simp [hs]) (by simp)]
      simp [hP]
    · simp [hP]
  rw [h1, h1]
  by_cases hjk : j = k <;> by_cases hli : l = i
  · subst hjk hli; simp
  · subst hjk; simp [hli, Matrix.single_mul_single_of_ne]
  · subst hli; simp [hjk, Matrix.single_mul_single_of_ne]
  · simp [hjk, hli, Matrix.single_mul_single_of_ne]

end GeneralLinearLieAlgebras

/-- `gl_n(R)` is a Lie ring whose bracket is its product. -/
instance GeneralLinearLieAlgebras.instLieRing (n : ℕ) (R : Type*) [CommRing R] :
    LieRing (GeneralLinearLieAlgebras n R) :=
  StructAlg.lieRing
    (StructAlg.mul_self_of_commutator _ GeneralLinearLieAlgebras.tensor_commutator
      (MatrixAlgebras.basis n R).linearIndependent)
    (StructAlg.leibniz_of_commutator _ GeneralLinearLieAlgebras.tensor_commutator
      (MatrixAlgebras.basis n R).linearIndependent)

/-- `gl_n(R)` is a Lie algebra over `R`. -/
instance GeneralLinearLieAlgebras.instLieAlgebra (n : ℕ) (R : Type*) [CommRing R] :
    LieAlgebra R (GeneralLinearLieAlgebras n R) :=
  StructAlg.lieAlgebra
    (StructAlg.mul_self_of_commutator _ GeneralLinearLieAlgebras.tensor_commutator
      (MatrixAlgebras.basis n R).linearIndependent)
    (StructAlg.leibniz_of_commutator _ GeneralLinearLieAlgebras.tensor_commutator
      (MatrixAlgebras.basis n R).linearIndependent)

end Catalogue
