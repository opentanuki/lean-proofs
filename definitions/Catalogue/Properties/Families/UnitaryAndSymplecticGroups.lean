import Catalogue.Properties.Support.LieGroups
import OpenTanuki.AlgebraicGroups.Coverings
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Lemmas shared by the properties of the unitary and symplectic groups `U(n)`, `SU(n)`,
`SU(2)`, `SU(3)`, `Sp_{2n}`, and `Sp(n)`.

* `isCompactAlgGroup_of_orthogonal`: an affine matrix group over `ℝ` whose real points are
  orthogonal matrices is compact. On orthogonal matrices the inverse determinant is the
  determinant, so the real points are the orthogonal matrices that solve the defining equations
  with the determinant in place of the inverse determinant, a closed set, and the entries of an
  orthogonal matrix lie in `[-1, 1]`.
* `complexRealFormUnit`, `quaternionRealFormUnit`, `quaternionSU2Unit`: the invertible real
  matrices of complex unitary matrices, of quaternionic matrices `Q` with `Q* Q = 1`, and of unit
  quaternions.
* `abs_le_one_of_transpose_mul_self`: the entries of a real orthogonal matrix have absolute value
  at most `1`. -/

namespace Catalogue.Properties

open OpenTanuki OpenTanuki.AlgebraicGroups Matrix MvPolynomial Quaternion

variable {n : ℕ}

/-! ### Invertible real forms -/

/-- The invertible real form `[[A, -B], [B, A]]` of a complex unitary matrix `U = A + iB`. -/
noncomputable def complexRealFormUnit (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : GL (Fin (n + n)) ℝ :=
  ⟨MatrixAlgGroup.complexRealForm n U, MatrixAlgGroup.complexRealForm n (star U),
    by rw [← map_mul, (Matrix.mem_unitaryGroup_iff).mp hU, map_one],
    by rw [← map_mul, (Matrix.mem_unitaryGroup_iff').mp hU, map_one]⟩

@[simp] theorem complexRealFormUnit_val (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ((complexRealFormUnit U hU : GL (Fin (n + n)) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      MatrixAlgGroup.complexRealForm n U := rfl

/-- Let `U` and `V` be complex unitary matrices with `UV ≠ VU`. Then their invertible real forms
do not commute. -/
theorem complexRealFormUnit_mul_ne {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hne : U * V ≠ V * U) :
    complexRealFormUnit U hU * complexRealFormUnit V hV ≠
      complexRealFormUnit V hV * complexRealFormUnit U hU := fun h => by
  have := congrArg (fun g : GL (Fin (n + n)) ℝ => (g : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)) h
  simp only [Units.val_mul, complexRealFormUnit_val, ← map_mul] at this
  exact hne (MatrixAlgGroup.complexRealForm_injective this)

/-- The invertible real form of degree `4n` of a quaternionic matrix `Q` with `Q* Q = 1`. -/
noncomputable def quaternionRealFormUnit (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hQ : star Q * Q = 1) :
    GL (Fin (n * 4)) ℝ :=
  ⟨MatrixAlgGroup.quaternionRealForm n Q, MatrixAlgGroup.quaternionRealForm n (star Q),
    by rw [← map_mul, mul_eq_one_comm.mp hQ, map_one],
    by rw [← map_mul, hQ, map_one]⟩

@[simp] theorem quaternionRealFormUnit_val (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hQ : star Q * Q = 1) :
    ((quaternionRealFormUnit Q hQ : GL (Fin (n * 4)) ℝ) : Matrix (Fin (n * 4)) (Fin (n * 4)) ℝ) =
      MatrixAlgGroup.quaternionRealForm n Q := rfl

/-- The invertible real form `quaternionSU2Matrix q` of a unit quaternion `q`. -/
noncomputable def quaternionSU2Unit (q : ℍ[ℝ]) (hq : q ∈ _root_.unitary ℍ[ℝ]) :
    GL (Fin (2 + 2)) ℝ :=
  ⟨MatrixAlgGroup.quaternionSU2Matrix ℝ q, MatrixAlgGroup.quaternionSU2Matrix ℝ (star q),
    by rw [← MatrixAlgGroup.quaternionSU2Matrix_mul, Unitary.mul_star_self_of_mem hq,
      MatrixAlgGroup.quaternionSU2Matrix_one],
    by rw [← MatrixAlgGroup.quaternionSU2Matrix_mul, Unitary.star_mul_self_of_mem hq,
      MatrixAlgGroup.quaternionSU2Matrix_one]⟩

@[simp] theorem quaternionSU2Unit_val (q : ℍ[ℝ]) (hq : q ∈ _root_.unitary ℍ[ℝ]) :
    ((quaternionSU2Unit q hq : GL (Fin (2 + 2)) ℝ) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ) =
      MatrixAlgGroup.quaternionSU2Matrix ℝ q := rfl

/-! ### Complex unitary witnesses -/

/-- Let `d` be a vector of complex numbers of absolute value `1`. Then the diagonal matrix
`diag(d)` is unitary. -/
theorem diagonal_mem_unitaryGroup {d : Fin n → ℂ} (hd : ∀ k, star (d k) * d k = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  exact hd k

/-- Let `σ` be a permutation of `Fin n`. Then the permutation matrix of `σ` is unitary. -/
theorem permMatrix_mem_unitaryGroup (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

end Catalogue.Properties
