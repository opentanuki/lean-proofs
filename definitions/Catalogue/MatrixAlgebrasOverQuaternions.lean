import Catalogue.Support.Matrices
import Catalogue.Quaternions

/-! The matrix algebras over the quaternions and their maps: O000410 (Matrix algebras over the
quaternions), M001550 (Quaternion matrix multiplication), M001551 (Quaternion matrix-vector
product), M001552 (Quaternion matrix conjugate transpose), and M001553 (Quaternion matrix inverse).

The algebra `M_n(ℍ_R)` is Mathlib's `Matrix (Fin n) (Fin n) ℍ[R]` over `R`, with the basis
`e_s E_pq` ordered first by `s` and then by rows, `matrixBasisOver` of the basis `1, i, j, k` of
record O000004, so that `e_s E_pq` has the index `n² s + n p + q`: the coordinates of `X` are the
entries of `X_0, X_1, X_2, X_3` with `X = X_0 + X_1 i + X_2 j + X_3 k`. The inverse is a rational
map over a field, the formula `quaternionMatrixInverseAt` at the variables, and
`quaternionMatrixInverseAt_eq` computes the formula at a point from a product
`L(X) L(Y) = c • 1`. -/

namespace Catalogue

open OpenTanuki Module

/-- The algebra `M_n(ℍ_R)` of `n × n` matrices with entries in the quaternions `ℍ_R` over a
commutative ring `R`, multiplied as matrices with the Hamilton product of the entries in the order
of the factors. -/
abbrev MatrixAlgebrasOverQuaternions (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Matrix (Fin n) (Fin n) (Quaternions R)

/-- The basis `e_s E_pq` of `M_n(ℍ_R)`, `e_0 = 1`, `e_1 = i`, `e_2 = j`, `e_3 = k`, ordered first by
`s` and then by rows: the element with index `n² s + n p + q` is `e_s E_pq`. -/
noncomputable def MatrixAlgebrasOverQuaternions.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (4 * (n * n))) R (MatrixAlgebrasOverQuaternions n R) :=
  matrixBasisOver (Quaternions.basis R) n

/-- Quaternion matrix multiplication, the bilinear map `(X, Y) ↦ XY` with `z_pv := ∑ q, x_pq y_qv`,
each product a Hamilton product in the order of the factors. -/
noncomputable def quaternionMatrixMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    MatrixAlgebrasOverQuaternions n R →ₗ[R] MatrixAlgebrasOverQuaternions n R →ₗ[R]
      MatrixAlgebrasOverQuaternions n R :=
  LinearMap.mul R (MatrixAlgebrasOverQuaternions n R)

/-- The conjugate transpose `(X*)_pq := x̄_qp` of an `n × n` quaternion matrix, with the conjugation
`a + bi + cj + dk ↦ a - bi - cj - dk` of record M000004. -/
def quaternionMatrixConjugateTranspose (n : ℕ) (R : Type*) [CommRing R] :
    MatrixAlgebrasOverQuaternions n R →ₗ[R] MatrixAlgebrasOverQuaternions n R where
  toFun X := Matrix.of fun p q => quaternionConjugation R (X q p)
  map_add' X Y := Matrix.ext fun p q => by
    simp only [Matrix.of_apply, Matrix.add_apply, map_add]
  map_smul' c X := Matrix.ext fun p q => by
    simp only [Matrix.of_apply, Matrix.smul_apply, map_smul, RingHom.id_apply]

/-- The product `z := Wv` of an `m × n` quaternion matrix `W = W_0 + W_1 i + W_2 j + W_3 k` and a
quaternion vector `v = v_0 + v_1 i + v_2 j + v_3 k` of length `n`: `z_p := ∑ q, w_pq v_q`, each a
Hamilton product with the matrix entry on the left. The coordinates of `W` are the entries of
`W_0, W_1, W_2, W_3`, each in row-major order (index `mn s + n p + q`), those of `v` the entries of
`v_0, …, v_3` (index `n s + q`), and those of `z` the entries of `z_0, …, z_3` (index `m s + p`). -/
noncomputable def quaternionMatrixVectorProduct (m n : ℕ) (R : Type*) [CommRing R] :
    (Fin (4 * (m * n)) → R) →ₗ[R] (Fin (4 * n) → R) →ₗ[R] (Fin (4 * m) → R) :=
  ((Matrix.mulVecBilin R R).compl₁₂
    (LinearMap.pi fun p : Fin m => LinearMap.pi fun q : Fin n =>
      (Quaternions.basis R).equivFun.symm.toLinearMap ∘ₗ
        LinearMap.funLeft R R fun s : Fin 4 => finProdFinEquiv (s, finProdFinEquiv (p, q)))
    (LinearMap.pi fun q : Fin n => (Quaternions.basis R).equivFun.symm.toLinearMap ∘ₗ
      LinearMap.funLeft R R fun s : Fin 4 => finProdFinEquiv (s, q))).compr₂
    (LinearMap.pi fun o : Fin (4 * m) =>
      (LinearMap.proj (finProdFinEquiv.symm o).1 ∘ₗ (Quaternions.basis R).equivFun.toLinearMap) ∘ₗ
        LinearMap.proj (finProdFinEquiv.symm o).2)

/-- The coordinate `m s + p` of the product is the coordinate `s` of `z_p = ∑ q, w_pq v_q`, where
`w_pq` and `v_q` have the coordinates `W (mn s + n p + q)` and `v (n s + q)`. -/
theorem quaternionMatrixVectorProduct_apply (m n : ℕ) (R : Type*) [CommRing R]
    (W : Fin (4 * (m * n)) → R) (v : Fin (4 * n) → R) (s : Fin 4) (p : Fin m) :
    quaternionMatrixVectorProduct m n R W v (finProdFinEquiv (s, p)) =
      (Quaternions.basis R).repr ((Matrix.of fun p q => (Quaternions.basis R).equivFun.symm
          fun t => W (finProdFinEquiv (t, finProdFinEquiv (p, q)))).mulVec
        (fun q => (Quaternions.basis R).equivFun.symm fun t => v (finProdFinEquiv (t, q))) p)
        s := by
  simp only [quaternionMatrixVectorProduct, LinearMap.compr₂_apply, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Equiv.symm_apply_apply]
  rfl

/-- The matrix `L(X)` over `S` of left multiplication by `X = X_0 + X_1 i + X_2 j + X_3 k` on
`ℍ^n ≅ S^{4n}`, the block matrix
`((X_0, -X_1, -X_2, -X_3), (X_1, X_0, -X_3, X_2), (X_2, X_3, X_0, -X_1), (X_3, -X_2, X_1, X_0))`,
with the row and column `(s, p)` at the index `n s + p`. -/
def quaternionLeftMultiplicationMatrix {S : Type*} [CommRing S] {n : ℕ}
    (X : Fin 4 → Matrix (Fin n) (Fin n) S) : Matrix (Fin (4 * n)) (Fin (4 * n)) S :=
  let B : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) S) :=
    !![X 0, -X 1, -X 2, -X 3; X 1, X 0, -X 3, X 2; X 2, X 3, X 0, -X 1; X 3, -X 2, X 1, X 0]
  Matrix.of fun a b => B (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
    (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2

/-- The first block column of `L(Y)` holds the blocks `Y_0, Y_1, Y_2, Y_3`: its entry in the row
`n s + p` and the column `q` is the entry `(p, q)` of `Y_s`. -/
theorem quaternionLeftMultiplicationMatrix_apply_zero {S : Type*} [CommRing S] {n : ℕ}
    (Y : Fin 4 → Matrix (Fin n) (Fin n) S) (s : Fin 4) (p q : Fin n) :
    quaternionLeftMultiplicationMatrix Y (finProdFinEquiv (s, p)) (finProdFinEquiv (0, q)) =
      Y s p q := by
  simp only [quaternionLeftMultiplicationMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  fin_cases s <;> rfl

/-- The inverse of the `n × n` quaternion matrix `X` with the coordinates `x` over a field `K`, read
off the first block column of `L(X)⁻¹ := det L(X)⁻¹ adj L(X)`: its coordinates in the basis
`e_s E_pq`. When `det L(X) ≠ 0` this is the inverse of `X`. -/
noncomputable def quaternionMatrixInverseAt (n : ℕ) {K : Type*} [Field K]
    (x : Fin (4 * (n * n)) → K) : Fin (4 * (n * n)) → K :=
  let L := quaternionLeftMultiplicationMatrix fun s => Matrix.of fun p q =>
    x (finProdFinEquiv (s, finProdFinEquiv (p, q)))
  let Linv := L.det⁻¹ • L.adjugate
  fun o => Linv (finProdFinEquiv ((finProdFinEquiv.symm o).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1))
    (finProdFinEquiv ((0 : Fin 4), (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2))

/-- If `L(X) L(Y) = c • 1` for the quaternion matrices `X` and `Y` with the coordinates `x` and `y`
and a nonzero `c`, then the inverse of `X` has the coordinates `c⁻¹ • y`. -/
theorem quaternionMatrixInverseAt_eq (n : ℕ) {K : Type*} [Field K] (x y : Fin (4 * (n * n)) → K)
    (c : K) (hc : c ≠ 0)
    (h : quaternionLeftMultiplicationMatrix (fun s => Matrix.of fun p q =>
        x (finProdFinEquiv (s, finProdFinEquiv (p, q)))) *
      quaternionLeftMultiplicationMatrix (fun s => Matrix.of fun p q =>
        y (finProdFinEquiv (s, finProdFinEquiv (p, q)))) = c • 1) :
    quaternionMatrixInverseAt n x = c⁻¹ • y := by
  have hinv : (quaternionLeftMultiplicationMatrix fun s => Matrix.of fun p q =>
      x (finProdFinEquiv (s, finProdFinEquiv (p, q))))⁻¹ =
      c⁻¹ • quaternionLeftMultiplicationMatrix fun s => Matrix.of fun p q =>
        y (finProdFinEquiv (s, finProdFinEquiv (p, q))) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [Matrix.inv_def, Ring.inverse_eq_inv'] at hinv
  funext o
  obtain ⟨⟨s, pq⟩, rfl⟩ := finProdFinEquiv.surjective o
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective pq
  simp only [quaternionMatrixInverseAt, Equiv.symm_apply_apply]
  rw [hinv, Matrix.smul_apply, quaternionLeftMultiplicationMatrix_apply_zero, Matrix.of_apply,
    Pi.smul_apply]

/-- The inverse `X⁻¹` of an `n × n` quaternion matrix over a field `F`, defined by
`L(X⁻¹) := L(X)⁻¹ = det L(X)⁻¹ adj L(X)` and read off the first block column of `L(X)⁻¹`: its
coordinates in the basis `e_s E_pq` as rational functions of the coordinates of `X`, the formula
`quaternionMatrixInverseAt` at the variables. -/
noncomputable def quaternionMatrixInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (4 * (n * n)) → StraightLine.Division.RatFun (4 * (n * n)) F :=
  quaternionMatrixInverseAt n (StraightLine.Division.vars (4 * (n * n)) F)

end Catalogue
