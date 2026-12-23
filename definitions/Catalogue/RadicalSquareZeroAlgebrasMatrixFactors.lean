import Catalogue.Support.HopfQuiverLocal
import Mathlib.Algebra.BigOperators.Fin

/-! The split associative algebras with radical square zero and their maps: O000272 (Split
associative algebras with radical square zero), M000522 (Multiplication of the split
radical-square-zero algebras), M000830 (Split radical-square-zero algebra squaring), and M000831
(Split radical-square-zero algebra commutator).

For sizes `b : Fin t → ℕ` and multiplicities `M : Fin t → Fin t → ℕ`, the algebra
`R(b, M) := ⊕_i M_{b_i}(F) ⊕ ⊕_{i,j} (F^{b_i × b_j})^{m_ij}` has a basis of matrix units, one set for
each summand: a summand is a kind `β`, either `inl i` for the simple factor `M_{b_i}(F)` or
`inr ⟨(i, j), c⟩` for the copy `c` of `F^{b_i × b_j}`, and its matrix unit `E_pq` is `⟨β, (p, q)⟩`,
with the row `p` indexed by the rows of block `i` and the column `q` by the columns of block `i` or
`j`. As in the record, the simple factors come first, in the order of
`i`, then the bimodule summands, ordered by `(i, j)` and then by the copy `c`, and within each
summand the matrix units are in row-major order (`indexEquiv`). Two matrix units `E_pq` of `β` and
`E_q'r` of `β'` multiply to the matrix unit `E_pr` of the summand of the nonsimple factor (or of
the simple one when both are simple) when the column block of `β` is the row block of `β'`,
`q = q'`, and not both are bimodule units, and to zero otherwise; these are the products of the
record. No `Ring` instance is given: the record's associativity and identity (the sum of the
diagonal units of the simple factors) are not proved here, and the tests check the products for
two small cases. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace RadicalSquareZeroAlgebrasMatrixFactors

/-- The summands: `inl i` is the simple factor `M_{b_i}(F)`, and `inr ⟨(i, j), c⟩` the copy `c` of
the bimodule `F^{b_i × b_j}`. -/
abbrev Kind (t : ℕ) (M : Fin t → Fin t → ℕ) : Type := Fin t ⊕ (Σ ij : Fin t × Fin t, Fin (M ij.1 ij.2))

/-- The block of the rows of a summand. -/
def rowBlock {t : ℕ} {M : Fin t → Fin t → ℕ} : Kind t M → Fin t
  | .inl i => i
  | .inr ⟨ij, _⟩ => ij.1

/-- The block of the columns of a summand. -/
def colBlock {t : ℕ} {M : Fin t → Fin t → ℕ} : Kind t M → Fin t
  | .inl i => i
  | .inr ⟨ij, _⟩ => ij.2

/-- The basis elements: the matrix unit `E_pq` of the summand `β` is `⟨β, (p, q)⟩`. -/
abbrev Index (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) : Type :=
  Σ β : Kind t M, Fin (b (rowBlock β)) × Fin (b (colBlock β))

/-- The relation `IsProduct x y z` that the product of the matrix units `x = E_pq` of `β` and
`y = E_q'r` of `β'` is `z`: the column block of `β` is the row block of `β'`, `q = q'`, not both
`β` and `β'` are bimodule summands, and `z` is the unit `E_pr` of `β` when `β` is a bimodule
summand and of `β'` otherwise. -/
def IsProduct {t : ℕ} {b : Fin t → ℕ} {M : Fin t → Fin t → ℕ} (x y z : Index t b M) : Prop :=
  colBlock x.1 = rowBlock y.1 ∧ (x.2.2 : ℕ) = y.2.1 ∧ ¬ (x.1.isRight ∧ y.1.isRight) ∧
    z.1 = (if x.1.isRight then x.1 else y.1) ∧ (z.2.1 : ℕ) = x.2.1 ∧ (z.2.2 : ℕ) = y.2.2

/-- Whether a matrix unit is the product of two others is decidable. -/
instance IsProduct.decidable {t : ℕ} {b : Fin t → ℕ} {M : Fin t → Fin t → ℕ}
    (x y z : Index t b M) :
    Decidable (IsProduct x y z) := by
  unfold IsProduct; infer_instance

/-- The dimension `∑_i b_i^2 + ∑_{i,j} m_ij b_i b_j`, written as the sum over the simple factors and
the sum over the pairs `(i, j)` numbered by `finProdFinEquiv`. -/
theorem dim_eq (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) :
    ∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j =
      ∑ i, b i * b i + ∑ k : Fin (t * t), M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
        (b (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2) := by
  congr 1
  · exact sum_congr rfl fun i _ => sq (b i)
  · rw [finProdFinEquiv.symm.sum_comp (fun ij : Fin t × Fin t => M ij.1 ij.2 * (b ij.1 * b ij.2)),
      Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_assoc _ _ _

/-- The numbering of the basis: the simple factors `M_{b_i}(F)` in the order of `i`, then the
bimodule summands ordered by `(i, j)` and then by the copy `c`, the matrix units of each summand
in row-major order. -/
def indexEquiv (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) :
    Fin (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j) ≃ Index t b M :=
  (finCongr (dim_eq t b M)).trans <| finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr
      (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm))
      (finSigmaFinEquiv.symm.trans <|
        (Equiv.sigmaCongrLeft (β := fun ij : Fin t × Fin t => Fin (M ij.1 ij.2 * (b ij.1 * b ij.2)))
          finProdFinEquiv.symm).trans <|
        (Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm.trans <|
          (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
            (Equiv.sigmaEquivProd _ _).symm).trans
          (Equiv.sigmaAssoc fun (ij : Fin t × Fin t) (_ : Fin (M ij.1 ij.2)) =>
            Fin (b ij.1) × Fin (b ij.2)).symm)).trans
      (Equiv.sumSigmaDistrib fun β : Kind t M => Fin (b (rowBlock β)) × Fin (b (colBlock β))).symm

/-- The structure constants of `R(b, M)` in the basis of matrix units: the product of two matrix
units is `1` times their product when `IsProduct` holds, and `0` otherwise. -/
def tensor (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    Tensor (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j) (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j)
      (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j) F :=
  numbered (indexEquiv t b M) (relTensor IsProduct fun _ _ => 1)

end RadicalSquareZeroAlgebrasMatrixFactors

/-- The split algebra with radical square zero `R(b, M)` over a field `F`: the simple factors
`M_{b_i}(F)` and `m_ij` copies of the bimodules `F^{b_i × b_j}`, in which `M_{b_i}(F)` acts on
`F^{b_i × b_j}` on the left and `M_{b_j}(F)` on the right by matrix multiplication, distinct simple
factors multiply to zero, a simple factor acts by zero on the blocks that do not match its index,
and the product of two bimodule elements is zero. -/
abbrev RadicalSquareZeroAlgebrasMatrixFactors (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ)
    (F : Type*) [Field F] : Type _ :=
  StructAlg F (RadicalSquareZeroAlgebrasMatrixFactors.tensor t b M F)

/-- The basis of matrix units of `R(b, M)`, numbered by
`RadicalSquareZeroAlgebrasMatrixFactors.indexEquiv`. -/
noncomputable def RadicalSquareZeroAlgebrasMatrixFactors.basis (t : ℕ) (b : Fin t → ℕ)
    (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    Basis (Fin (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j)) F
      (RadicalSquareZeroAlgebrasMatrixFactors t b M F) :=
  StructAlg.basis

/-- The multiplication `(x, y) ↦ xy` of `R(b, M)`. -/
noncomputable def radicalSquareZeroMatrixFactorMultiplication (t : ℕ) (b : Fin t → ℕ)
    (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    RadicalSquareZeroAlgebrasMatrixFactors t b M F →ₗ[F] RadicalSquareZeroAlgebrasMatrixFactors t b M F →ₗ[F]
      RadicalSquareZeroAlgebrasMatrixFactors t b M F :=
  LinearMap.mul F (RadicalSquareZeroAlgebrasMatrixFactors t b M F)

/-- Squaring `x ↦ xx` in `R(b, M)`: the coordinates of the square in the basis of matrix units, as
polynomials in the coordinates of `x`. -/
noncomputable def radicalSquareZeroMatrixFactorSquaring (t : ℕ) (b : Fin t → ℕ)
    (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    Fin (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j) →
      MvPolynomial (Fin (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j)) F :=
  diagonalPolynomial (RadicalSquareZeroAlgebrasMatrixFactors.basis t b M F)
    (RadicalSquareZeroAlgebrasMatrixFactors.basis t b M F)
    (LinearMap.mul F (RadicalSquareZeroAlgebrasMatrixFactors t b M F))

/-- The commutator `(x, y) ↦ xy - yx` of `R(b, M)`. -/
noncomputable def radicalSquareZeroMatrixFactorCommutator (t : ℕ) (b : Fin t → ℕ)
    (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    RadicalSquareZeroAlgebrasMatrixFactors t b M F →ₗ[F] RadicalSquareZeroAlgebrasMatrixFactors t b M F →ₗ[F]
      RadicalSquareZeroAlgebrasMatrixFactors t b M F :=
  LinearMap.mul F (RadicalSquareZeroAlgebrasMatrixFactors t b M F) -
    (LinearMap.mul F (RadicalSquareZeroAlgebrasMatrixFactors t b M F)).flip

end Catalogue
