import Catalogue.Support.Matrices

/-! The mutations of full matrix algebras and their maps: O000234 (Mutations of full matrix
algebras), M000484 (Mutated matrix product), M000742 (Mutated matrix algebra squaring), M000743
(Mutated matrix algebra commutator), and M000744 (Mutated matrix algebra associator).

The algebra `M_n(F)^(λ)` is given by its structure constants
`λ ⟨n, n, n⟩_(x, y, z) + (1 - λ) ⟨n, n, n⟩_(y, x, z)` in the basis of matrix units ordered by rows,
with the library's matrix multiplication tensor `⟨n, n, n⟩`, so that `x ·_λ y = λ xy + (1 - λ) yx`
(`QuasiassociativeMatrixMutations.toMatrix_mul`). The record says that the algebra is unital, with
the identity matrix as its unit: `QuasiassociativeMatrixMutations.identity` is that element, and
`identity_mul` and `mul_identity` prove that it is a unit. The record does not say that the
algebra is associative, and no ring structure is given here. -/

namespace Catalogue

open OpenTanuki Finset Module

/-- The structure constants of `M_n(F)^(λ)` in the basis of matrix units ordered by rows:
`E_ij ·_λ E_kl := λ E_ij E_kl + (1 - λ) E_kl E_ij`. -/
def QuasiassociativeMatrixMutations.tensor (n : ℕ) (F : Type*) [Field F] (lam : F) :
    Tensor (n * n) (n * n) (n * n) F :=
  fun x y z => lam * Tensor.matMul n n n x y z + (1 - lam) * Tensor.matMul n n n y x z

/-- The mutation `M_n(F)^(λ)` of the full matrix algebra over a field `F`, the `n × n` matrices with
the product `X ·_λ Y := λ XY + (1 - λ) YX`. -/
abbrev QuasiassociativeMatrixMutations (n : ℕ) (F : Type*) [Field F] (lam : F) : Type _ :=
  StructAlg F (QuasiassociativeMatrixMutations.tensor n F lam)

/-- The basis of matrix units `E_ij` of `M_n(F)^(λ)` in lexicographic order of `(i, j)`: the element
with index `n i + j` is `E_ij`. -/
noncomputable def QuasiassociativeMatrixMutations.basis (n : ℕ) (F : Type*) [Field F] (lam : F) :
    Basis (Fin (n * n)) F (QuasiassociativeMatrixMutations n F lam) :=
  StructAlg.basis

/-- The product of `M_n(F)^(λ)` is `X ·_λ Y = λ XY + (1 - λ) YX` for the matrices with the entries
`x` and `y` in row-major order. -/
theorem QuasiassociativeMatrixMutations.toMatrix_mul (n : ℕ) (F : Type*) [Field F] (lam : F)
    (x y : QuasiassociativeMatrixMutations n F lam) :
    denseOfCoords n n (x * y) = lam • (denseOfCoords n n x * denseOfCoords n n y) +
      (1 - lam) • (denseOfCoords n n y * denseOfCoords n n x) := by
  have hT (u v : Fin (n * n) → F) : (Tensor.matMul n n n).eval u v =
      vecOfMatrix (denseOfCoords n n u * denseOfCoords n n v) := by
    rw [← Tensor.eval_matMul, vecOfMatrix_denseOfCoords, vecOfMatrix_denseOfCoords]
  have h : (x * y : QuasiassociativeMatrixMutations n F lam) =
      lam • (Tensor.matMul n n n).eval x y + (1 - lam) • (Tensor.matMul n n n).eval y x := by
    funext k
    simp only [StructAlg.mul_apply, tensor, Tensor.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  erw [hT x y, hT y x]
  ext i j
  simp [denseOfCoords, vecOfMatrix]

/-- The identity matrix as an element of `M_n(F)^(λ)`, with the coordinate `1` at the indices
`n i + i` and `0` elsewhere. -/
def QuasiassociativeMatrixMutations.identity (n : ℕ) (F : Type*) [Field F] (lam : F) :
    QuasiassociativeMatrixMutations n F lam :=
  vecOfMatrix (1 : Matrix (Fin n) (Fin n) F)

/-- The identity matrix is a left unit: `I ·_λ X = λ X + (1 - λ) X = X`. -/
theorem QuasiassociativeMatrixMutations.identity_mul (n : ℕ) (F : Type*) [Field F] (lam : F)
    (x : QuasiassociativeMatrixMutations n F lam) : identity n F lam * x = x := by
  apply denseOfCoords_injective n n
  rw [toMatrix_mul, identity, denseOfCoords_vecOfMatrix, Matrix.one_mul, Matrix.mul_one, ← add_smul,
    add_sub_cancel, one_smul]

/-- The identity matrix is a right unit: `X ·_λ I = λ X + (1 - λ) X = X`. -/
theorem QuasiassociativeMatrixMutations.mul_identity (n : ℕ) (F : Type*) [Field F] (lam : F)
    (x : QuasiassociativeMatrixMutations n F lam) : x * identity n F lam = x := by
  apply denseOfCoords_injective n n
  rw [toMatrix_mul, identity, denseOfCoords_vecOfMatrix, Matrix.one_mul, Matrix.mul_one, ← add_smul,
    add_sub_cancel, one_smul]

/-- The mutated product `(x, y) ↦ x ·_λ y`, the bilinear map of `M_n(F)^(λ)`. -/
noncomputable def mutatedMatrixProduct (n : ℕ) (F : Type*) [Field F] (lam : F) :
    QuasiassociativeMatrixMutations n F lam →ₗ[F] QuasiassociativeMatrixMutations n F lam →ₗ[F]
      QuasiassociativeMatrixMutations n F lam :=
  LinearMap.mul F (QuasiassociativeMatrixMutations n F lam)

/-- Squaring `x ↦ x ·_λ x` in `M_n(F)^(λ)`: the coordinates of the square as polynomials in the
coordinates of `x`. -/
noncomputable def mutatedMatrixSquaring (n : ℕ) (F : Type*) [Field F] (lam : F) :
    Fin (n * n) → MvPolynomial (Fin (n * n)) F :=
  diagonalPolynomial (QuasiassociativeMatrixMutations.basis n F lam)
    (QuasiassociativeMatrixMutations.basis n F lam)
    (LinearMap.mul F (QuasiassociativeMatrixMutations n F lam))

/-- The commutator `[x, y]_λ := x ·_λ y - y ·_λ x` in `M_n(F)^(λ)`. -/
noncomputable def mutatedMatrixCommutator (n : ℕ) (F : Type*) [Field F] (lam : F) :
    QuasiassociativeMatrixMutations n F lam →ₗ[F] QuasiassociativeMatrixMutations n F lam →ₗ[F]
      QuasiassociativeMatrixMutations n F lam :=
  LinearMap.mk₂ F (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- The associator `(x, y, z)_λ := (x ·_λ y) ·_λ z - x ·_λ (y ·_λ z)` in `M_n(F)^(λ)`, a trilinear
map. -/
noncomputable def mutatedMatrixAssociator (n : ℕ) (F : Type*) [Field F] (lam : F) :
    QuasiassociativeMatrixMutations n F lam →ₗ[F] QuasiassociativeMatrixMutations n F lam →ₗ[F]
      QuasiassociativeMatrixMutations n F lam →ₗ[F] QuasiassociativeMatrixMutations n F lam :=
  LinearMap.mk₂ F
    (fun x y => LinearMap.mul F _ (x * y) - LinearMap.mul F _ x ∘ₗ LinearMap.mul F _ y)
    (fun x x' y => LinearMap.ext fun z => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.mul_apply',
        LinearMap.comp_apply, add_mul]
      abel)
    (fun c x y => LinearMap.ext fun z => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mul_apply',
        LinearMap.comp_apply, smul_mul_assoc, smul_sub])
    (fun x y y' => LinearMap.ext fun z => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.mul_apply',
        LinearMap.comp_apply, add_mul, mul_add]
      abel)
    (fun c x y => LinearMap.ext fun z => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mul_apply',
        LinearMap.comp_apply, smul_mul_assoc, mul_smul_comm, smul_sub])

end Catalogue
