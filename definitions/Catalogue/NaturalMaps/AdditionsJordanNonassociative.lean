import Catalogue.Support.NaturalMaps
import Catalogue.BernsteinAlgebrasOneAnnihilatingCoordinate
import Catalogue.ChengKacJordanSuperalgebras
import Catalogue.EvolutionAlgebras
import Catalogue.HermitianJordanAlgebrasRankThree
import Catalogue.JordanAlgebrasComplexHermitianMatrices
import Catalogue.JordanAlgebrasFullMatrices
import Catalogue.JordanAlgebrasQuaternionHermitianMatrices
import Catalogue.JordanAlgebrasSymmetricMatrices
import Catalogue.JordanAlgebrasUpperTriangularMatrices
import Catalogue.JordanSuperalgebrasDt
import Catalogue.JordanSuperalgebrasOfSuperforms
import Catalogue.JordanSuperalgebrasVectorType
import Catalogue.KacJordanSuperalgebraK10
import Catalogue.KantorDoublesGrassmannPoisson
import Catalogue.KaplanskyJordanSuperalgebraK3
import Catalogue.MatsuoAlgebras
import Catalogue.MendelianGameticAlgebras
import Catalogue.MendelianZygoticAlgebras
import Catalogue.NortonAlgebrasBilinearFormsGraphs
import Catalogue.NortonAlgebrasGrassmannGraphs
import Catalogue.NortonAlgebrasHammingGraphs
import Catalogue.NortonAlgebrasJohnsonGraphs
import Catalogue.NortonSakumaAlgebra3a

/-! Lean definitions of the addition maps of the Jordan, Norton, and genetic algebras: M003480 (Norton-Sakuma algebra 3A addition), M003481 (Matsuo algebra addition), M003482 (Johnson graph Norton algebra addition), M003483 (Grassmann graph Norton algebra addition), M003484 (Bilinear forms graph Norton algebra addition), M003485 (Hamming graph Norton algebra addition), M003486 (Symmetric matrix Jordan algebra addition), M003487 (Full matrix Jordan algebra addition), M003488 (Complex Hermitian matrix Jordan algebra addition), M003489 (Rank-three Hermitian Jordan algebra addition), M003491 (Upper triangular matrix Jordan algebra addition), M003493 (Addition in the Kaplansky superalgebra K3), M003494 (Addition in the Jordan superalgebras D_t), M003495 (Addition in the Kac superalgebra K10), M003496 (Addition in the Jordan superalgebras of superforms), M003497 (Addition in the Cheng-Kac superalgebras), M003498 (Addition in the Kantor doubles of Grassmann algebras), M003499 (Addition in the Jordan superalgebras of vector type), M003510 (Evolution algebra addition), M003511 (Mendelian gametic algebra addition), M003512 (Mendelian zygotic algebra addition), M003513 (Bernstein algebra B(m, β) addition), M003606 (Quaternion Hermitian matrix Jordan algebra addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Norton-Sakuma algebra 3A addition (M003480), `(x, y) ↦ x + y` in the Norton-Sakuma algebra 3A (O000222):
output coordinate `k` is `x_k + y_k` in the basis `NortonSakumaAlgebra3a.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nortonSakuma3aAddition (F : Type*) [Field F] [CharZero F] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) F :=
  basisAddition (NortonSakumaAlgebra3a.basis F)

/-- Matsuo algebra addition (M003481), `(x, y) ↦ x + y` in the Matsuo algebras of Fischer spaces (O000223):
output coordinate `k` is `x_k + y_k` in the basis `MatsuoAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def matsuoAlgebraAddition {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d) (F : Type*) [Field F] [Invertible (2 : F)] (η : F) :
    Fin d → MvPolynomial (Fin (d + d)) F :=
  basisAddition (MatsuoAlgebras.basis Γ F η)

/-- Johnson graph Norton algebra addition (M003482), `(x, y) ↦ x + y` in the Norton algebras of the Johnson graphs J(n,2) (O000224):
output coordinate `k` is `x_k + y_k` in the basis `NortonAlgebrasJohnsonGraphs.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nortonJohnsonAddition (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    Fin (n * (n - 3) / 2) → MvPolynomial (Fin ((n * (n - 3) / 2) + (n * (n - 3) / 2))) F :=
  basisAddition (NortonAlgebrasJohnsonGraphs.basis n F)

/-- Grassmann graph Norton algebra addition (M003483), `(x, y) ↦ x + y` in the Norton algebras of the Grassmann graphs (O000225):
output coordinate `k` is `x_k + y_k` in the basis `NortonAlgebrasGrassmannGraphs.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nortonGrassmannAddition (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] :
    Fin ((q ^ n - 1) / (q - 1) - 1) → MvPolynomial (Fin (((q ^ n - 1) / (q - 1) - 1) + ((q ^ n - 1) / (q - 1) - 1))) F :=
  basisAddition (NortonAlgebrasGrassmannGraphs.basis n k q K σ F)

/-- Bilinear forms graph Norton algebra addition (M003484), `(x, y) ↦ x + y` in the Norton algebras of the bilinear forms graphs (O000226):
output coordinate `k` is `x_k + y_k` in the basis `NortonAlgebrasBilinearFormsGraphs.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nortonBilinearFormsAddition (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] :
    Fin (NortonAlgebrasBilinearFormsGraphs.dim d e i q σ) → MvPolynomial (Fin ((NortonAlgebrasBilinearFormsGraphs.dim d e i q σ) + (NortonAlgebrasBilinearFormsGraphs.dim d e i q σ))) F :=
  basisAddition (NortonAlgebrasBilinearFormsGraphs.basis d e i q K σ F)

/-- Hamming graph Norton algebra addition (M003485), `(x, y) ↦ x + y` in the Norton algebras of the Hamming graphs (O000227):
output coordinate `k` is `x_k + y_k` in the basis `NortonAlgebrasHammingGraphs.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nortonHammingAddition (n q i : ℕ) (F : Type*) [Field F] :
    Fin (n.choose i * (q - 1) ^ i) → MvPolynomial (Fin ((n.choose i * (q - 1) ^ i) + (n.choose i * (q - 1) ^ i))) F :=
  basisAddition (NortonAlgebrasHammingGraphs.basis n q i F)

/-- Symmetric matrix Jordan algebra addition (M003486), `(x, y) ↦ x + y` in the Jordan algebras of symmetric matrices (O000228):
output coordinate `k` is `x_k + y_k` in the basis `JordanAlgebrasSymmetricMatrices.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def symmetricMatrixJordanAddition (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin ((n * (n + 1) / 2) + (n * (n + 1) / 2))) F :=
  basisAddition (JordanAlgebrasSymmetricMatrices.basis n F)

/-- Full matrix Jordan algebra addition (M003487), `(x, y) ↦ x + y` in the special Jordan algebras of full matrix algebras (O000229):
output coordinate `k` is `x_k + y_k` in the basis `JordanAlgebrasFullMatrices.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def matrixJordanAddition (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * n) → MvPolynomial (Fin ((n * n) + (n * n))) F :=
  basisAddition (JordanAlgebrasFullMatrices.basis n F)

/-- Complex Hermitian matrix Jordan algebra addition (M003488), `(x, y) ↦ x + y` in the real Jordan algebras of complex Hermitian matrices (O000230):
output coordinate `k` is `x_k + y_k` in the basis `JordanAlgebrasComplexHermitianMatrices.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def hermitianMatrixJordanAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → MvPolynomial (Fin ((n * n) + (n * n))) F :=
  basisAddition (JordanAlgebrasComplexHermitianMatrices.basis n F)

/-- Rank-three Hermitian Jordan algebra addition (M003489), `(x, y) ↦ x + y` in the hermitian Jordan algebras of rank three over the real composition algebras (O000231):
output coordinate `k` is `x_k + y_k` in the basis `HermitianJordanAlgebrasRankThree.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def hermitianRankThreeJordanAddition (m : ℕ) (F : Type*) [Field F] :
    Fin (3 + 3 * m) → MvPolynomial (Fin ((3 + 3 * m) + (3 + 3 * m))) F :=
  basisAddition (HermitianJordanAlgebrasRankThree.basis m F)

/-- Upper triangular matrix Jordan algebra addition (M003491), `(x, y) ↦ x + y` in the Jordan algebras of upper triangular matrices (O000233):
output coordinate `k` is `x_k + y_k` in the basis `JordanAlgebrasUpperTriangularMatrices.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def triangularJordanAddition (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin ((n * (n + 1) / 2) + (n * (n + 1) / 2))) F :=
  basisAddition (JordanAlgebrasUpperTriangularMatrices.basis n F)

/-- Addition in the Kaplansky superalgebra K3 (M003493), `(x, y) ↦ x + y` in the Kaplansky Jordan superalgebra K3 (O000235):
output coordinate `k` is `x_k + y_k` in the basis `KaplanskyJordanSuperalgebraK3.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheKaplanskySuperalgebraK3 (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin 3 → MvPolynomial (Fin (3 + 3)) F :=
  basisAddition (KaplanskyJordanSuperalgebraK3.basis F)

/-- Addition in the Jordan superalgebras D_t (M003494), `(x, y) ↦ x + y` in the Jordan superalgebras D_t (O000236):
output coordinate `k` is `x_k + y_k` in the basis `JordanSuperalgebrasDt.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheJordanSuperalgebrasDT (F : Type*) [Field F] [Invertible (2 : F)] (t : F) :
    Fin 4 → MvPolynomial (Fin (4 + 4)) F :=
  basisAddition (JordanSuperalgebrasDt.basis F t)

/-- Addition in the Kac superalgebra K10 (M003495), `(x, y) ↦ x + y` in the Kac Jordan superalgebra K10 (O000237):
output coordinate `k` is `x_k + y_k` in the basis `KacJordanSuperalgebraK10.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheKacSuperalgebraK10 (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin 10 → MvPolynomial (Fin (10 + 10)) F :=
  basisAddition (KacJordanSuperalgebraK10.basis F)

/-- Addition in the Jordan superalgebras of superforms (M003496), `(x, y) ↦ x + y` in the Jordan superalgebras of nondegenerate superforms (O000238):
output coordinate `k` is `x_k + y_k` in the basis `JordanSuperalgebrasOfSuperforms.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheJordanSuperalgebrasOfSuperforms (m n : ℕ) (F : Type*) [Field F] :
    Fin (1 + m + 2 * n) → MvPolynomial (Fin ((1 + m + 2 * n) + (1 + m + 2 * n))) F :=
  basisAddition (JordanSuperalgebrasOfSuperforms.basis m n F)

/-- Addition in the Cheng-Kac superalgebras (M003497), `(x, y) ↦ x + y` in the Cheng-Kac Jordan superalgebras over truncated polynomials (O000239):
output coordinate `k` is `x_k + y_k` in the basis `ChengKacJordanSuperalgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheChengKacSuperalgebras (p : ℕ) (F : Type*) [Field F] :
    Fin (8 * p) → MvPolynomial (Fin ((8 * p) + (8 * p))) F :=
  basisAddition (ChengKacJordanSuperalgebras.basis p F)

/-- Addition in the Kantor doubles of Grassmann algebras (M003498), `(x, y) ↦ x + y` in the Kantor doubles of the Grassmann-Poisson superalgebras (O000240):
output coordinate `k` is `x_k + y_k` in the basis `KantorDoublesGrassmannPoisson.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheKantorDoublesOfGrassmannAlgebras (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ (n + 1)) → MvPolynomial (Fin ((2 ^ (n + 1)) + (2 ^ (n + 1)))) F :=
  basisAddition (KantorDoublesGrassmannPoisson.basis n F)

/-- Addition in the Jordan superalgebras of vector type (M003499), `(x, y) ↦ x + y` in the Jordan superalgebras of vector type over truncated polynomials (O000241):
output coordinate `k` is `x_k + y_k` in the basis `JordanSuperalgebrasVectorType.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheJordanSuperalgebrasOfVectorType (p : ℕ) (F : Type*) [Field F] :
    Fin (2 * p) → MvPolynomial (Fin ((2 * p) + (2 * p))) F :=
  basisAddition (JordanSuperalgebrasVectorType.basis p F)

/-- Evolution algebra addition (M003510), `(x, y) ↦ x + y` in the evolution algebras in a natural basis (O000252):
output coordinate `k` is `x_k + y_k` in the basis `EvolutionAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def evolutionAlgebraAddition (d : ℕ) (F : Type*) [Field F] (A : Matrix (Fin d) (Fin d) F) :
    Fin d → MvPolynomial (Fin (d + d)) F :=
  basisAddition (EvolutionAlgebras.basis d F A)

/-- Mendelian gametic algebra addition (M003511), `(x, y) ↦ x + y` in the Mendelian gametic algebras of one locus (O000253):
output coordinate `k` is `x_k + y_k` in the basis `MendelianGameticAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def mendelianGameticAddition (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin n → MvPolynomial (Fin (n + n)) F :=
  basisAddition (MendelianGameticAlgebras.basis n F)

/-- Mendelian zygotic algebra addition (M003512), `(x, y) ↦ x + y` in the Mendelian zygotic algebras of one locus (O000254):
output coordinate `k` is `x_k + y_k` in the basis `MendelianZygoticAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def mendelianZygoticAddition (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin ((n * (n + 1) / 2) + (n * (n + 1) / 2))) F :=
  basisAddition (MendelianZygoticAlgebras.basis n F)

/-- Bernstein algebra B(m, β) addition (M003513), `(x, y) ↦ x + y` in the Bernstein algebras with one annihilating Peirce coordinate (O000255):
output coordinate `k` is `x_k + y_k` in the basis `BernsteinAlgebrasOneAnnihilatingCoordinate.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def bernsteinAlgebraAddition (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (β : Matrix (Fin m) (Fin m) F) :
    Fin (m + 2) → MvPolynomial (Fin ((m + 2) + (m + 2))) F :=
  basisAddition (BernsteinAlgebrasOneAnnihilatingCoordinate.basis m F β)

/-- Quaternion Hermitian matrix Jordan algebra addition (M003606), `(x, y) ↦ x + y` in the real Jordan algebras of quaternion Hermitian matrices (O000411):
output coordinate `k` is `x_k + y_k` in the basis `JordanAlgebrasQuaternionHermitianMatrices.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def quaternionHermitianMatrixJordanAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (2 * n - 1)) → MvPolynomial (Fin ((n * (2 * n - 1)) + (n * (2 * n - 1)))) F :=
  basisAddition (JordanAlgebrasQuaternionHermitianMatrices.basis n F)

end Catalogue
