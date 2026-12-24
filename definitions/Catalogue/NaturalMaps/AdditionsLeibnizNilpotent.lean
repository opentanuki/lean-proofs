import Catalogue.Support.NaturalMaps
import Catalogue.AlexanderQuandleAlgebras
import Catalogue.AlmostAbelianLieAlgebras
import Catalogue.ConjugationQuandleAlgebras
import Catalogue.CurrentHeisenbergLieAlgebras
import Catalogue.DifferentiationNovikovAlgebras
import Catalogue.FiliformLieAlgebrasM1
import Catalogue.FiliformLieAlgebrasM2
import Catalogue.FreeNilpotentLieAlgebras
import Catalogue.GeneralLinearLieSuperalgebras
import Catalogue.GraphLieAlgebras
import Catalogue.HeisenbergLieAlgebras
import Catalogue.JacobsonWittAlgebras
import Catalogue.KaplanskyTypeFourLieAlgebras
import Catalogue.LeibnizAlgebrasL34
import Catalogue.NilpotentLieAlgebrasLieAlgdb
import Catalogue.NullFiliformLeibnizAlgebras
import Catalogue.NullFiliformZinbielAlgebras
import Catalogue.OneParametricFiliformLeibnizAlgebras
import Catalogue.OrthosymplecticLieSuperalgebras
import Catalogue.QueerLieSuperalgebras
import Catalogue.SymplecticBlockLieAlgebras
import Catalogue.TriangularLieAlgebras
import Catalogue.TruncatedFreePreLieAlgebras
import Catalogue.TruncatedPositiveWittAlgebras
import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare
import Catalogue.ZassenhausAlgebras
import Catalogue.ZinbielAlgebraZ42
import Catalogue.ZinbielAlgebraZ43
import Catalogue.ZinbielAlgebrasZ44
import Catalogue.ZinbielAlgebrasZ45

/-! Lean definitions of the addition maps of the nilpotent, modular, and super Lie algebras, Leibniz and Zinbiel algebras, and quandle algebras: M003462 (Heisenberg Lie algebra addition), M003463 (Current Heisenberg Lie algebra addition), M003464 (Almost-abelian Lie algebra addition), M003465 (Free nilpotent Lie algebra addition), M003466 (Graph Lie algebra addition), M003467 (Addition in the filiform Lie algebras m2(n)), M003468 (Addition in the filiform Lie algebras m1(2k)), M003469 (Addition in the truncated positive Witt algebras), M003470 (Triangular Lie algebra addition), M003471 (Addition in a classified nilpotent Lie algebra), M003472 (Addition in the Kaplansky type-four Lie algebras), M003473 (Jacobson-Witt algebra addition), M003474 (Zassenhaus algebra addition), M003475 (Symplectic Block Lie algebra addition), M003476 (General linear Lie superalgebra addition), M003477 (Addition in the orthosymplectic Lie superalgebras osp(1|2n)), M003478 (Queer Lie superalgebra addition), M003500 (Truncated free pre-Lie algebra addition), M003501 (Differentiation Novikov algebra addition), M003502 (One-parametric filiform Leibniz algebra addition), M003503 (Null-filiform Leibniz algebra addition), M003504 (Null-filiform Zinbiel algebra addition), M003505 (Leibniz algebra L^3_4(α) addition), M003506 (Zinbiel algebra Z^4_2 addition), M003507 (Zinbiel algebra Z^4_3 addition), M003508 (Zinbiel algebra Z^4_4(α) addition), M003509 (Zinbiel algebra Z^4_5(α) addition), M003514 (Two-step nilpotent algebra N(B) addition), M003539 (Alexander quandle algebra addition), M003540 (Conjugation quandle algebra addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Heisenberg Lie algebra addition (M003462), `(x, y) ↦ x + y` in the Heisenberg Lie algebras (O000204):
output coordinate `k` is `x_k + y_k` in the basis `HeisenbergLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def heisenbergLieAlgebraAddition (m : ℕ) (F : Type*) [Field F] :
    Fin (2 * m + 1) → MvPolynomial (Fin ((2 * m + 1) + (2 * m + 1))) F :=
  basisAddition (HeisenbergLieAlgebras.basis m F)

/-- Current Heisenberg Lie algebra addition (M003463), `(x, y) ↦ x + y` in the current Heisenberg Lie algebras over the dual numbers (O000205):
output coordinate `k` is `x_k + y_k` in the basis `CurrentHeisenbergLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def currentHeisenbergLieAlgebraAddition (m : ℕ) (F : Type*) [Field F] :
    Fin (4 * m + 2) → MvPolynomial (Fin ((4 * m + 2) + (4 * m + 2))) F :=
  basisAddition (CurrentHeisenbergLieAlgebras.basis m F)

/-- Almost-abelian Lie algebra addition (M003464), `(x, y) ↦ x + y` in the almost-abelian Lie algebras (O000206):
output coordinate `k` is `x_k + y_k` in the basis `AlmostAbelianLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def almostAbelianLieAlgebraAddition (d : ℕ) (F : Type*) [Field F] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    Fin d → MvPolynomial (Fin (d + d)) F :=
  basisAddition (AlmostAbelianLieAlgebras.basis d F D)

/-- Free nilpotent Lie algebra addition (M003465), `(x, y) ↦ x + y` in the free nilpotent Lie algebras (O000207):
output coordinate `k` is `x_k + y_k` in the basis `FreeNilpotentLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def freeNilpotentLieAlgebraAddition (r c : ℕ) (F : Type*) [Field F] :
    Fin ((FreeNilpotentLieAlgebras.hallList r c).length) → MvPolynomial (Fin (((FreeNilpotentLieAlgebras.hallList r c).length) + ((FreeNilpotentLieAlgebras.hallList r c).length))) F :=
  basisAddition (FreeNilpotentLieAlgebras.basis r c F)

/-- Graph Lie algebra addition (M003466), `(x, y) ↦ x + y` in the two-step nilpotent Lie algebras of graphs (O000208):
output coordinate `k` is `x_k + y_k` in the basis `GraphLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def graphLieAlgebraAddition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : Type*) [Field F] :
    Fin (n + (GraphLieAlgebras.edges G).length) → MvPolynomial (Fin ((n + (GraphLieAlgebras.edges G).length) + (n + (GraphLieAlgebras.edges G).length))) F :=
  basisAddition (GraphLieAlgebras.basis G F)

/-- Addition in the filiform Lie algebras m2(n) (M003467), `(x, y) ↦ x + y` in the filiform Lie algebras m2(n) (O000209):
output coordinate `k` is `x_k + y_k` in the basis `FiliformLieAlgebrasM2.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheFiliformLieAlgebrasM2n (n : ℕ) (F : Type*) [Field F] :
    Fin n → MvPolynomial (Fin (n + n)) F :=
  basisAddition (FiliformLieAlgebrasM2.basis n F)

/-- Addition in the filiform Lie algebras m1(2k) (M003468), `(x, y) ↦ x + y` in the even-dimensional graded filiform Lie algebras m1(2k) (O000210):
output coordinate `k` is `x_k + y_k` in the basis `FiliformLieAlgebrasM1.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheFiliformLieAlgebrasM12k (k : ℕ) (F : Type*) [Field F] :
    Fin (2 * k) → MvPolynomial (Fin ((2 * k) + (2 * k))) F :=
  basisAddition (FiliformLieAlgebrasM1.basis k F)

/-- Addition in the truncated positive Witt algebras (M003469), `(x, y) ↦ x + y` in the truncated positive Witt algebras (O000211):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedPositiveWittAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheTruncatedPositiveWittAlgebras (n : ℕ) (F : Type*) [Field F] :
    Fin n → MvPolynomial (Fin (n + n)) F :=
  basisAddition (TruncatedPositiveWittAlgebras.basis n F)

/-- Triangular Lie algebra addition (M003470), `(x, y) ↦ x + y` in the Lie algebras of upper triangular matrices (O000212):
output coordinate `k` is `x_k + y_k` in the basis `TriangularLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def triangularLieAlgebraAddition (n : ℕ) (strict : Bool) (F : Type*) [Field F] :
    Fin (TriangularLieAlgebras.dim n strict) → MvPolynomial (Fin ((TriangularLieAlgebras.dim n strict) + (TriangularLieAlgebras.dim n strict))) F :=
  basisAddition (TriangularLieAlgebras.basis n strict F)

/-- Addition in a classified nilpotent Lie algebra (M003471), `(x, y) ↦ x + y` in the classified nilpotent Lie algebras of small dimension (O000213):
output coordinate `k` is `x_k + y_k` in the basis `NilpotentLieAlgebrasLieAlgdb.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInAClassifiedNilpotentLieAlgebra (n : ℕ) (F : Type*) [Field F] (t : List (ℕ × ℕ × ℕ × F)) :
    Fin n → MvPolynomial (Fin (n + n)) F :=
  basisAddition (NilpotentLieAlgebrasLieAlgdb.basis n F t)

/-- Addition in the Kaplansky type-four Lie algebras (M003472), `(x, y) ↦ x + y` in the Kaplansky type-four Lie algebras (O000214):
output coordinate `k` is `x_k + y_k` in the basis `KaplanskyTypeFourLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheKaplanskyTypeFourLieAlgebras (m a : ℕ) (F : Type*) [Field F] [CharP F 2] :
    Fin ((KaplanskyTypeFourLieAlgebras.gamma m a).length) → MvPolynomial (Fin (((KaplanskyTypeFourLieAlgebras.gamma m a).length) + ((KaplanskyTypeFourLieAlgebras.gamma m a).length))) F :=
  basisAddition (KaplanskyTypeFourLieAlgebras.basis m a F)

/-- Jacobson-Witt algebra addition (M003473), `(x, y) ↦ x + y` in the Jacobson-Witt algebras (O000215):
output coordinate `k` is `x_k + y_k` in the basis `JacobsonWittAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def jacobsonWittAlgebraAddition (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    Fin (n * p ^ n) → MvPolynomial (Fin ((n * p ^ n) + (n * p ^ n))) F :=
  basisAddition (JacobsonWittAlgebras.basis n p F)

/-- Zassenhaus algebra addition (M003474), `(x, y) ↦ x + y` in the Zassenhaus algebras (O000216):
output coordinate `k` is `x_k + y_k` in the basis `ZassenhausAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def zassenhausAlgebraAddition (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    Fin (p ^ r) → MvPolynomial (Fin ((p ^ r) + (p ^ r))) F :=
  basisAddition (ZassenhausAlgebras.basis p r e F)

/-- Symplectic Block Lie algebra addition (M003475), `(x, y) ↦ x + y` in the symplectic Block Lie algebras (O000217):
output coordinate `k` is `x_k + y_k` in the basis `SymplecticBlockLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def symplecticBlockLieAlgebraAddition (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    Fin (p ^ (2 * m) - 1) → MvPolynomial (Fin ((p ^ (2 * m) - 1) + (p ^ (2 * m) - 1))) F :=
  basisAddition (SymplecticBlockLieAlgebras.basis m p F)

/-- General linear Lie superalgebra addition (M003476), `(x, y) ↦ x + y` in the general linear Lie superalgebras (O000218):
output coordinate `k` is `x_k + y_k` in the basis `GeneralLinearLieSuperalgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def generalLinearLieSuperalgebraAddition (m n : ℕ) (F : Type*) [Field F] :
    Fin ((m + n) ^ 2) → MvPolynomial (Fin (((m + n) ^ 2) + ((m + n) ^ 2))) F :=
  basisAddition (GeneralLinearLieSuperalgebras.basis m n F)

/-- Addition in the orthosymplectic Lie superalgebras osp(1|2n) (M003477), `(x, y) ↦ x + y` in the orthosymplectic Lie superalgebras osp(1|2n) (O000219):
output coordinate `k` is `x_k + y_k` in the basis `OrthosymplecticLieSuperalgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheOrthosymplecticLieSuperalgebrasOsp12n (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (2 * n + 1) + 2 * n) → MvPolynomial (Fin ((n * (2 * n + 1) + 2 * n) + (n * (2 * n + 1) + 2 * n))) F :=
  basisAddition (OrthosymplecticLieSuperalgebras.basis n F)

/-- Queer Lie superalgebra addition (M003478), `(x, y) ↦ x + y` in the queer Lie superalgebras (O000220):
output coordinate `k` is `x_k + y_k` in the basis `QueerLieSuperalgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def queerLieSuperalgebraAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (2 * n ^ 2) → MvPolynomial (Fin ((2 * n ^ 2) + (2 * n ^ 2))) F :=
  basisAddition (QueerLieSuperalgebras.basis n F)

/-- Truncated free pre-Lie algebra addition (M003500), `(x, y) ↦ x + y` in the truncated free pre-Lie algebras on one generator (O000242):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedFreePreLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedPreLieAddition (N : ℕ) (F : Type*) [Field F] :
    Fin ((TruncatedFreePreLieAlgebras.basisTrees N).length) → MvPolynomial (Fin (((TruncatedFreePreLieAlgebras.basisTrees N).length) + ((TruncatedFreePreLieAlgebras.basisTrees N).length))) F :=
  basisAddition (TruncatedFreePreLieAlgebras.basis N F)

/-- Differentiation Novikov algebra addition (M003501), `(x, y) ↦ x + y` in the differentiation Novikov algebras on truncated polynomials (O000243):
output coordinate `k` is `x_k + y_k` in the basis `DifferentiationNovikovAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def differentiationNovikovAddition (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    Fin p → MvPolynomial (Fin (p + p)) F :=
  basisAddition (DifferentiationNovikovAlgebras.basis p F)

/-- One-parametric filiform Leibniz algebra addition (M003502), `(x, y) ↦ x + y` in the one-parametric filiform Leibniz algebras (O000244):
output coordinate `k` is `x_k + y_k` in the basis `OneParametricFiliformLeibnizAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def filiformLeibnizAddition (n : ℕ) (F : Type*) [Field F] (θ : F) :
    Fin n → MvPolynomial (Fin (n + n)) F :=
  basisAddition (OneParametricFiliformLeibnizAlgebras.basis n F θ)

/-- Null-filiform Leibniz algebra addition (M003503), `(x, y) ↦ x + y` in the null-filiform Leibniz algebras (O000245):
output coordinate `k` is `x_k + y_k` in the basis `NullFiliformLeibnizAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nullFiliformLeibnizAddition (n : ℕ) (F : Type*) [Field F] :
    Fin n → MvPolynomial (Fin (n + n)) F :=
  basisAddition (NullFiliformLeibnizAlgebras.basis n F)

/-- Null-filiform Zinbiel algebra addition (M003504), `(x, y) ↦ x + y` in the null-filiform Zinbiel algebras (O000246):
output coordinate `k` is `x_k + y_k` in the basis `NullFiliformZinbielAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nullFiliformZinbielAddition (d : ℕ) (F : Type*) [Field F] :
    Fin d → MvPolynomial (Fin (d + d)) F :=
  basisAddition (NullFiliformZinbielAlgebras.basis d F)

/-- Leibniz algebra L^3_4(α) addition (M003505), `(x, y) ↦ x + y` in the three-dimensional Leibniz algebras L^3_4(α) (O000247):
output coordinate `k` is `x_k + y_k` in the basis `LeibnizAlgebrasL34.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def leibnizL34Addition (F : Type*) [Field F] (α : F) :
    Fin 3 → MvPolynomial (Fin (3 + 3)) F :=
  basisAddition (LeibnizAlgebrasL34.basis F α)

/-- Zinbiel algebra Z^4_2 addition (M003506), `(x, y) ↦ x + y` in the Zinbiel algebra Z^4_2 (O000248):
output coordinate `k` is `x_k + y_k` in the basis `ZinbielAlgebraZ42.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def zinbielZ42Addition (F : Type*) [Field F] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) F :=
  basisAddition (ZinbielAlgebraZ42.basis F)

/-- Zinbiel algebra Z^4_3 addition (M003507), `(x, y) ↦ x + y` in the Zinbiel algebra Z^4_3 (O000249):
output coordinate `k` is `x_k + y_k` in the basis `ZinbielAlgebraZ43.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def zinbielZ43Addition (F : Type*) [Field F] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) F :=
  basisAddition (ZinbielAlgebraZ43.basis F)

/-- Zinbiel algebra Z^4_4(α) addition (M003508), `(x, y) ↦ x + y` in the Zinbiel algebras Z^4_4(α) (O000250):
output coordinate `k` is `x_k + y_k` in the basis `ZinbielAlgebrasZ44.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def zinbielZ44Addition (F : Type*) [Field F] (α : F) :
    Fin 4 → MvPolynomial (Fin (4 + 4)) F :=
  basisAddition (ZinbielAlgebrasZ44.basis F α)

/-- Zinbiel algebra Z^4_5(α) addition (M003509), `(x, y) ↦ x + y` in the Zinbiel algebras Z^4_5(α) (O000251):
output coordinate `k` is `x_k + y_k` in the basis `ZinbielAlgebrasZ45.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def zinbielZ45Addition (F : Type*) [Field F] (α : F) :
    Fin 4 → MvPolynomial (Fin (4 + 4)) F :=
  basisAddition (ZinbielAlgebrasZ45.basis F α)

/-- Two-step nilpotent algebra N(B) addition (M003514), `(x, y) ↦ x + y` in the two-step nilpotent algebras with one-dimensional square (O000256):
output coordinate `k` is `x_k + y_k` in the basis `TwoStepNilpotentAlgebrasOneDimensionalSquare.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def twoStepNilpotentAddition (d : ℕ) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    Fin d → MvPolynomial (Fin (d + d)) F :=
  basisAddition (TwoStepNilpotentAlgebrasOneDimensionalSquare.basis d F B)

/-- Alexander quandle algebra addition (M003539), `(x, y) ↦ x + y` in the Alexander quandle algebras (O000281):
output coordinate `k` is `x_k + y_k` in the basis `AlexanderQuandleAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def alexanderQuandleAddition (A : Type*) [AddCommGroup A] [Fintype A] (φ : A ≃+ A) (F : Type*) [Field F] {N : ℕ} (e : A ≃ Fin N) :
    Fin N → MvPolynomial (Fin (N + N)) F :=
  basisAddition (AlexanderQuandleAlgebras.basis A φ F e)

/-- Conjugation quandle algebra addition (M003540), `(x, y) ↦ x + y` in the conjugation quandle algebras of finite groups (O000282):
output coordinate `k` is `x_k + y_k` in the basis `ConjugationQuandleAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def conjugationQuandleAddition (G : Type*) [Group G] [Fintype G] (F : Type*) [Field F] {N : ℕ} (e : G ≃ Fin N) :
    Fin N → MvPolynomial (Fin (N + N)) F :=
  basisAddition (ConjugationQuandleAlgebras.basis G F e)

end Catalogue
