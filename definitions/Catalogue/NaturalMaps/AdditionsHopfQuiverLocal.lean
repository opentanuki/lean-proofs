import Catalogue.Support.NaturalMaps
import Catalogue.ApolarAlgebras
import Catalogue.BeilinsonAlgebras
import Catalogue.ErdmannSchrollAlgebra
import Catalogue.ExteriorBosonizationHopfAlgebras
import Catalogue.FominKirillovAlgebras
import Catalogue.FominKirillovE3Deformations
import Catalogue.GrassmannianCohomologyAlgebras
import Catalogue.MonomialAlgebrasRadicalCubeZero
import Catalogue.PreprojectiveAlgebrasTypeA
import Catalogue.QuantumCompleteIntersections
import Catalogue.RadicalSquareZeroAlgebrasMatrixFactors
import Catalogue.RadicalSquareZeroPathAlgebras
import Catalogue.RestrictedEnvelopingAlgebrasHeisenberg
import Catalogue.RestrictedEnvelopingAlgebrasSl2
import Catalogue.SymmetricNakayamaAlgebras
import Catalogue.TaftAlgebras
import Catalogue.TetrahedralNicholsAlgebra
import Catalogue.TruncatedDirichletConvolutionAlgebras
import Catalogue.TruncatedFreeAssociativeAlgebras
import Catalogue.TruncatedSkewPolynomialAlgebras
import Catalogue.TruncatedUnitaryConvolutionAlgebras
import Catalogue.TwistedDrinfeldDoubles
import Catalogue.VerlindeFusionAlgebrasA1
import Catalogue.ZigzagAlgebras

/-! Lean definitions of the addition maps of the local, quiver, Nichols, and Hopf algebras: M003443 (Truncated Dirichlet convolution addition), M003444 (Truncated unitary convolution addition), M003445 (Truncated noncommutative polynomial addition), M003448 (Apolar algebra addition), M003449 (Grassmannian cohomology addition), M003450 (Quantum complete intersection addition), M003451 (Truncated skew polynomial addition), M003523 (Radical-square-zero path algebra addition), M003524 (Type A preprojective algebra addition), M003525 (Beilinson algebra addition), M003526 (Symmetric Nakayama algebra addition), M003527 (Zigzag algebra addition), M003528 (Erdmann-Schroll algebra addition), M003529 (Radical-cube-zero monomial algebra addition), M003530 (Split radical-square-zero algebra addition), M003531 (Fomin-Kirillov algebra addition), M003532 (Deformed Fomin-Kirillov algebra addition), M003533 (Tetrahedral Nichols algebra addition), M003534 (Twisted Drinfeld double addition), M003535 (Hopf algebra E(n) addition), M003536 (Taft algebra addition), M003537 (Restricted Heisenberg enveloping algebra addition), M003538 (Restricted sl2 enveloping algebra addition), M003557 (A1 Verlinde fusion algebra addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Truncated Dirichlet convolution addition (M003443), `(x, y) ↦ x + y` in the truncated Dirichlet convolution algebras (O000115):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedDirichletConvolutionAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedDirichletConvolutionAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin (n + n)) R :=
  basisAddition (TruncatedDirichletConvolutionAlgebras.basis n R)

/-- Truncated unitary convolution addition (M003444), `(x, y) ↦ x + y` in the truncated unitary convolution algebras (O000116):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedUnitaryConvolutionAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedUnitaryConvolutionAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin (n + n)) R :=
  basisAddition (TruncatedUnitaryConvolutionAlgebras.basis n R)

/-- Truncated noncommutative polynomial addition (M003445), `(x, y) ↦ x + y` in the truncated free associative algebras (O000117):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedFreeAssociativeAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedFreeAssociativeAddition (r d : ℕ) (R : Type*) [CommRing R] :
    Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) → MvPolynomial (Fin ((∑ l : Fin (d + 1), r ^ (l : ℕ)) + (∑ l : Fin (d + 1), r ^ (l : ℕ)))) R :=
  basisAddition (TruncatedFreeAssociativeAlgebras.basis r d R)

/-- Apolar algebra addition (M003448), `(x, y) ↦ x + y` in the apolar algebras (O000120):
output coordinate `k` is `x_k + y_k` in the basis `ApolarAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def apolarAlgebraAddition (r : ℕ) (K : Type*) [Field K] [DecidableEq K] (F : MvPolynomial (Fin r) K) :
    Fin (ApolarAlgebras.dim r K F) → MvPolynomial (Fin ((ApolarAlgebras.dim r K F) + (ApolarAlgebras.dim r K F))) K :=
  basisAddition (ApolarAlgebras.basis r K F)

/-- Grassmannian cohomology addition (M003449), `(x, y) ↦ x + y` in the Grassmannian cohomology algebras (O000121):
output coordinate `k` is `x_k + y_k` in the basis `GrassmannianCohomologyAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def grassmannianCohomologyAddition (k n : ℕ) (R : Type*) [CommRing R] :
    Fin (n.choose k) → MvPolynomial (Fin ((n.choose k) + (n.choose k))) R :=
  basisAddition (GrassmannianCohomologyAlgebras.basis k n R)

/-- Quantum complete intersection addition (M003450), `(x, y) ↦ x + y` in the quantum complete intersections (O000122):
output coordinate `k` is `x_k + y_k` in the basis `QuantumCompleteIntersections.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def quantumCompleteIntersectionAddition (n : ℕ) (K : Type*) [Field K] (q : K) :
    Fin (n * n) → MvPolynomial (Fin ((n * n) + (n * n))) K :=
  basisAddition (QuantumCompleteIntersections.basis n K q)

/-- Truncated skew polynomial addition (M003451), `(x, y) ↦ x + y` in the truncated skew polynomial algebras (O000123):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedSkewPolynomialAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedSkewPolynomialAddition (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) :
    Fin (m * n) → MvPolynomial (Fin ((m * n) + (m * n))) K :=
  basisAddition (TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg)

/-- Radical-square-zero path algebra addition (M003523), `(x, y) ↦ x + y` in the radical-square-zero path algebras (O000265):
output coordinate `k` is `x_k + y_k` in the basis `RadicalSquareZeroPathAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def radicalSquareZeroPathAddition (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] :
    Fin (v + a) → MvPolynomial (Fin ((v + a) + (v + a))) F :=
  basisAddition (RadicalSquareZeroPathAlgebras.basis v a s t F)

/-- Type A preprojective algebra addition (M003524), `(x, y) ↦ x + y` in the preprojective algebras of type A (O000266):
output coordinate `k` is `x_k + y_k` in the basis `PreprojectiveAlgebrasTypeA.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def preprojectiveTypeAAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (n + 1) * (n + 2) / 6) → MvPolynomial (Fin ((n * (n + 1) * (n + 2) / 6) + (n * (n + 1) * (n + 2) / 6))) F :=
  basisAddition (PreprojectiveAlgebrasTypeA.basis n F)

/-- Beilinson algebra addition (M003525), `(x, y) ↦ x + y` in the Beilinson algebras (O000267):
output coordinate `k` is `x_k + y_k` in the basis `BeilinsonAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def beilinsonAddition (ℓ m : ℕ) (F : Type*) [Field F] :
    Fin (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k) → MvPolynomial (Fin ((∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k) + (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k))) F :=
  basisAddition (BeilinsonAlgebras.basis ℓ m F)

/-- Symmetric Nakayama algebra addition (M003526), `(x, y) ↦ x + y` in the symmetric Nakayama algebras of truncated oriented cycles (O000268):
output coordinate `k` is `x_k + y_k` in the basis `SymmetricNakayamaAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def symmetricNakayamaAddition (r m : ℕ) (F : Type*) [Field F] :
    Fin (r * (m * r + 1)) → MvPolynomial (Fin ((r * (m * r + 1)) + (r * (m * r + 1)))) F :=
  basisAddition (SymmetricNakayamaAlgebras.basis r m F)

/-- Zigzag algebra addition (M003527), `(x, y) ↦ x + y` in the zigzag algebras of graphs (O000269):
output coordinate `k` is `x_k + y_k` in the basis `ZigzagAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def zigzagAddition {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (F : Type*) [Field F] :
    Fin (2 * v + 2 * #Γ.edgeFinset) → MvPolynomial (Fin ((2 * v + 2 * #Γ.edgeFinset) + (2 * v + 2 * #Γ.edgeFinset))) F :=
  basisAddition (ZigzagAlgebras.basis Γ F)

/-- Erdmann-Schroll algebra addition (M003528), `(x, y) ↦ x + y` in the basic algebra of the Hecke algebra of S_4 at q = -1 (O000270):
output coordinate `k` is `x_k + y_k` in the basis `ErdmannSchrollAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def erdmannSchrollAddition (F : Type*) [Field F] :
    Fin 11 → MvPolynomial (Fin (11 + 11)) F :=
  basisAddition (ErdmannSchrollAlgebra.basis F)

/-- Radical-cube-zero monomial algebra addition (M003529), `(x, y) ↦ x + y` in the monomial algebras with radical cube zero (O000271):
output coordinate `k` is `x_k + y_k` in the basis `MonomialAlgebrasRadicalCubeZero.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def monomialRadicalCubeZeroAddition (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (unital : Bool) (F : Type*) [Field F] :
    Fin ((if unital then 1 else 0) + r + s) → MvPolynomial (Fin (((if unital then 1 else 0) + r + s) + ((if unital then 1 else 0) + r + s))) F :=
  basisAddition (MonomialAlgebrasRadicalCubeZero.basis r s S unital F)

/-- Split radical-square-zero algebra addition (M003530), `(x, y) ↦ x + y` in the split associative algebras with radical square zero (O000272):
output coordinate `k` is `x_k + y_k` in the basis `RadicalSquareZeroAlgebrasMatrixFactors.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def radicalSquareZeroMatrixFactorAddition (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    Fin (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j) → MvPolynomial (Fin ((∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j) + (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j))) F :=
  basisAddition (RadicalSquareZeroAlgebrasMatrixFactors.basis t b M F)

/-- Fomin-Kirillov algebra addition (M003531), `(x, y) ↦ x + y` in the Fomin-Kirillov algebras (O000273):
output coordinate `k` is `x_k + y_k` in the basis `FominKirillovAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def fominKirillovAddition (F : Type*) [Field F] :
    Fin 12 → MvPolynomial (Fin (12 + 12)) F :=
  basisAddition (FominKirillovAlgebras.basis F)

/-- Deformed Fomin-Kirillov algebra addition (M003532), `(x, y) ↦ x + y` in the PBW deformations of the Fomin-Kirillov algebra E_3 (O000274):
output coordinate `k` is `x_k + y_k` in the basis `FominKirillovE3Deformations.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def fominKirillovE3DeformationAddition (F : Type*) [Field F] (α₁ α₂ : F) :
    Fin 12 → MvPolynomial (Fin (12 + 12)) F :=
  basisAddition (FominKirillovE3Deformations.basis F α₁ α₂)

/-- Tetrahedral Nichols algebra addition (M003533), `(x, y) ↦ x + y` in the Nichols algebra of the tetrahedral rack (O000275):
output coordinate `k` is `x_k + y_k` in the basis `TetrahedralNicholsAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def tetrahedralNicholsAddition (F : Type*) [Field F] :
    Fin 72 → MvPolynomial (Fin (72 + 72)) F :=
  basisAddition (TetrahedralNicholsAlgebra.basis F)

/-- Twisted Drinfeld double addition (M003534), `(x, y) ↦ x + y` in the twisted Drinfeld doubles of finite groups (O000276):
output coordinate `k` is `x_k + y_k` in the basis `TwistedDrinfeldDoubles.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def twistedDrinfeldDoubleAddition (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :
    Fin (N * N) → MvPolynomial (Fin ((N * N) + (N * N))) F :=
  basisAddition (TwistedDrinfeldDoubles.basis G N e F ω)

/-- Hopf algebra E(n) addition (M003535), `(x, y) ↦ x + y` in the Hopf algebras E(n) (O000277):
output coordinate `k` is `x_k + y_k` in the basis `ExteriorBosonizationHopfAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def exteriorBosonizationAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ (n + 1)) → MvPolynomial (Fin ((2 ^ (n + 1)) + (2 ^ (n + 1)))) F :=
  basisAddition (ExteriorBosonizationHopfAlgebras.basis n F)

/-- Taft algebra addition (M003536), `(x, y) ↦ x + y` in the Taft algebras (O000278):
output coordinate `k` is `x_k + y_k` in the basis `TaftAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def taftAddition (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    Fin (n * n) → MvPolynomial (Fin ((n * n) + (n * n))) F :=
  basisAddition (TaftAlgebras.basis n F ζ hζ)

/-- Restricted Heisenberg enveloping algebra addition (M003537), `(x, y) ↦ x + y` in the restricted enveloping algebras of Heisenberg Lie algebras (O000279):
output coordinate `k` is `x_k + y_k` in the basis `RestrictedEnvelopingAlgebrasHeisenberg.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def restrictedHeisenbergEnvelopingAddition (m p : ℕ) (F : Type*) [Field F] [CharP F p] :
    Fin (p ^ (2 * m + 1)) → MvPolynomial (Fin ((p ^ (2 * m + 1)) + (p ^ (2 * m + 1)))) F :=
  basisAddition (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F)

/-- Restricted sl2 enveloping algebra addition (M003538), `(x, y) ↦ x + y` in the restricted enveloping algebras of sl2 (O000280):
output coordinate `k` is `x_k + y_k` in the basis `RestrictedEnvelopingAlgebrasSl2.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def restrictedSl2EnvelopingAddition (p : ℕ) (F : Type*) [Field F] [CharP F p] :
    Fin (p ^ 3) → MvPolynomial (Fin ((p ^ 3) + (p ^ 3))) F :=
  basisAddition (RestrictedEnvelopingAlgebrasSl2.basis p F)

/-- A1 Verlinde fusion algebra addition (M003557), `(x, y) ↦ x + y` in the Verlinde fusion algebras of type A1 (O000299):
output coordinate `k` is `x_k + y_k` in the basis `VerlindeFusionAlgebrasA1.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def verlindeA1FusionAddition (k : ℕ) (F : Type*) [Field F] :
    Fin (k + 1) → MvPolynomial (Fin ((k + 1) + (k + 1))) F :=
  basisAddition (VerlindeFusionAlgebrasA1.basis k F)

end Catalogue
