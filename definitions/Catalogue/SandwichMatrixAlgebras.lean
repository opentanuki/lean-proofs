import Catalogue.Support.Matrices

/-! The sandwich matrix algebras and their maps: O000108 (Sandwich matrix algebras), M000307
(Sandwich matrix multiplication), M000659 (Sandwich matrix squaring), and M000660 (Sandwich matrix
commutator).

The algebra `M(a, b; P)` is given by its structure constants `E_ij ∘ E_kl := P_jk E_il` in the basis
of matrix units `E_ij` of the `a × b` matrices, ordered by rows (index `b i + j`), so that
`X ∘ Y = XPY` (`SandwichMatrixAlgebras.toMatrix_mul`). The product is associative, which gives a
non-unital ring structure. The record does not say that the algebra is unital, and it need not have
an identity: for `a = b = 1` and `P = 0` it has none (`not_exists_identity`). -/

namespace Catalogue

open OpenTanuki Finset Module

/-- The structure constants of `M(a, b; P)` in the basis of matrix units ordered by rows:
`E_ij ∘ E_kl := P_jk E_il`. -/
def SandwichMatrixAlgebras.tensor (a b : ℕ) (R : Type*) [CommRing R]
    (P : Matrix (Fin b) (Fin a) R) : Tensor (a * b) (a * b) (a * b) R :=
  fun x y z => if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm z).1 ∧
      (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm z).2 then
    P (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).1 else 0

/-- The sandwich algebra `M(a, b; P)` of `a × b` matrices over a commutative ring `R` with the
product `X ∘ Y := XPY` for a `b × a` sandwich matrix `P`. -/
abbrev SandwichMatrixAlgebras (a b : ℕ) (R : Type*) [CommRing R] (P : Matrix (Fin b) (Fin a) R) :
    Type _ :=
  StructAlg R (SandwichMatrixAlgebras.tensor a b R P)

/-- The basis of matrix units `E_ij` of `M(a, b; P)`, ordered by rows: the element with index
`b i + j` is `E_ij`. -/
noncomputable def SandwichMatrixAlgebras.basis (a b : ℕ) (R : Type*) [CommRing R]
    (P : Matrix (Fin b) (Fin a) R) : Basis (Fin (a * b)) R (SandwichMatrixAlgebras a b R P) :=
  StructAlg.basis

namespace SandwichMatrixAlgebras

variable {a b : ℕ} {R : Type*} [CommRing R] {P : Matrix (Fin b) (Fin a) R}

/-- The product of `M(a, b; P)` is `X ∘ Y = XPY` for the matrices with the entries `x` and `y` in
row-major order. -/
theorem toMatrix_mul (x y : SandwichMatrixAlgebras a b R P) :
    denseOfCoords a b (x * y) = denseOfCoords a b x * P * denseOfCoords a b y := by
  ext i l
  simp only [denseOfCoords, Matrix.of_apply, StructAlg.mul_apply, Matrix.mul_apply, tensor]
  have hs (g : Fin (a * b) → R) :
      ∑ u, g u = ∑ p : Fin a, ∑ q : Fin b, g (finProdFinEquiv (p, q)) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [hs (fun u => ∑ v, _), hs]
  simp only [Equiv.symm_apply_apply, ite_and, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single i (fun i' h => by simp [h])]
  simp only [ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, Fintype.sum_eq_single l (fun l' h => by simp [h])]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun j _ => by ring

end SandwichMatrixAlgebras

/-- The product of `M(a, b; P)` is associative, `(XPY)PZ = XP(YPZ)`, which makes it a non-unital
ring. -/
instance SandwichMatrixAlgebras.instNonUnitalRing (a b : ℕ) (R : Type*) [CommRing R]
    (P : Matrix (Fin b) (Fin a) R) : NonUnitalRing (SandwichMatrixAlgebras a b R P) :=
  { (inferInstance : NonUnitalNonAssocRing (SandwichMatrixAlgebras a b R P)) with
    mul_assoc := fun x y z => denseOfCoords_injective a b (by
      rw [SandwichMatrixAlgebras.toMatrix_mul, SandwichMatrixAlgebras.toMatrix_mul,
        SandwichMatrixAlgebras.toMatrix_mul, SandwichMatrixAlgebras.toMatrix_mul]
      simp only [Matrix.mul_assoc]) }

/-- For `a = b = 1` and `P = 0` over a nontrivial ring every product vanishes, so no element `e`
satisfies `e ∘ x = x` for all `x`. -/
theorem SandwichMatrixAlgebras.not_exists_identity (R : Type*) [CommRing R] [Nontrivial R] :
    ¬∃ e : SandwichMatrixAlgebras 1 1 R 0, ∀ x, e * x = x := by
  rintro ⟨e, he⟩
  have h := congrArg (fun M => M 0 0) (SandwichMatrixAlgebras.toMatrix_mul e fun _ => 1)
  erw [he] at h
  simp [denseOfCoords] at h

/-- Sandwich matrix multiplication `(X, Y) ↦ XPY`, the bilinear map of `M(a, b; P)`. -/
noncomputable def sandwichMatrixMultiplication (a b : ℕ) (R : Type*) [CommRing R]
    (P : Matrix (Fin b) (Fin a) R) :
    SandwichMatrixAlgebras a b R P →ₗ[R] SandwichMatrixAlgebras a b R P →ₗ[R]
      SandwichMatrixAlgebras a b R P :=
  LinearMap.mul R (SandwichMatrixAlgebras a b R P)

/-- Sandwich matrix squaring `X ↦ XPX`: the entries of `XPX` in row-major order as polynomials in
the entries of `X`. -/
noncomputable def sandwichMatrixSquaring (a b : ℕ) (R : Type*) [CommRing R]
    (P : Matrix (Fin b) (Fin a) R) : Fin (a * b) → MvPolynomial (Fin (a * b)) R :=
  diagonalPolynomial (SandwichMatrixAlgebras.basis a b R P) (SandwichMatrixAlgebras.basis a b R P)
    (LinearMap.mul R (SandwichMatrixAlgebras a b R P))

/-- The commutator `X ∘ Y - Y ∘ X = XPY - YPX` of two `a × b` matrices. -/
noncomputable def sandwichMatrixCommutator (a b : ℕ) (R : Type*) [CommRing R]
    (P : Matrix (Fin b) (Fin a) R) :
    SandwichMatrixAlgebras a b R P →ₗ[R] SandwichMatrixAlgebras a b R P →ₗ[R]
      SandwichMatrixAlgebras a b R P :=
  LinearMap.mk₂ R (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

end Catalogue
