import Catalogue.Support.StructAlgInverse
import Mathlib.Tactic.NormNum.Prime
import Catalogue.ApolarAlgebras
import Catalogue.BeilinsonAlgebras
import Catalogue.BrauerAlgebras
import Catalogue.FaceSemigroupAlgebrasLineArrangements
import Catalogue.FiniteDimensionalPolynomialQuotients
import Catalogue.FominKirillovE3Deformations
import Catalogue.GrassmannianCohomologyAlgebras
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.HammingTerwilligerAlgebras
import Catalogue.IwahoriHeckeAlgebras
import Catalogue.KiselmanMonoidAlgebras
import Catalogue.LinearizedPolynomialAlgebras
import Catalogue.MlDsaPolynomialRing
import Catalogue.MlKemPolynomialRing
import Catalogue.MotzkinAlgebras
import Catalogue.PartialCyclicShiftMonoidAlgebras
import Catalogue.PartitionAlgebras
import Catalogue.PreprojectiveAlgebrasTypeA
import Catalogue.PrimaryMatrixCentralizerAlgebras
import Catalogue.RadicalSquareZeroAlgebrasMatrixFactors
import Catalogue.RestrictedEnvelopingAlgebrasHeisenberg
import Catalogue.RestrictedEnvelopingAlgebrasSl2
import Catalogue.SchurAlgebras
import Catalogue.SolomonTitsAlgebras
import Catalogue.TemperleyLiebAlgebras
import Catalogue.TetrahedralNicholsAlgebra
import Catalogue.TruncatedSkewPolynomialAlgebras
import Catalogue.TwistedDrinfeldDoubles
import Catalogue.VerlindeFusionAlgebrasA1
import Catalogue.ZeroSchurAlgebras

/-! Lean definitions of the inverse maps of unital associative algebras: M003660, M003661, M003662, M003663, M003664, M003665, M003666, M003667, M003668, M003669, M003670, M003671, M003672, M003673, M003674, M003675, M003676, M003677, M003678, M003679, M003680, M003681, M003682, M003683, M003684, M003685, M003686 from the structure tensor and the identity
(`StructAlg.unitInverseRational`), and M003687, M003688, M003689 from a basis of a ring (`inverseRational`). Each
is the rational map `x ↦ x⁻¹` in the coordinates of the basis of its algebra over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- The modulus `3329` of ML-KEM is prime. -/
instance fact_prime_3329 : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- The modulus `8380417` of ML-DSA is prime. -/
instance fact_prime_8380417 : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- Inverse in centralizer algebras of primary matrices (M003660), `x ↦ x⁻¹` in the centralizer algebras of primary matrices (O000107) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def inverseInCentralizerAlgebrasOfPrimaryMatrices (K : Type*) [Field K] (g : K[X]) (d r : ℕ) (parts : Fin r → ℕ) :=
  StructAlg.unitInverseRational (PrimaryMatrixCentralizerAlgebras.tensor K g d r parts)

/-- Apolar algebra inverse (M003661), `x ↦ x⁻¹` in the apolar algebras (O000120) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def apolarAlgebraInverse (r : ℕ) (K : Type*) [Field K] [DecidableEq K] (F : MvPolynomial (Fin r) K) :=
  StructAlg.unitInverseRational (ApolarAlgebras.tensor r K F)

/-- Grassmannian cohomology inverse (M003662), `x ↦ x⁻¹` in the Grassmannian cohomology algebras (O000121) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def grassmannianCohomologyInverse (k n : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (GrassmannianCohomologyAlgebras.tensor k n F)

/-- Truncated skew polynomial inverse (M003663), `x ↦ x⁻¹` in the truncated skew polynomial algebras (O000123) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def truncatedSkewPolynomialInverse (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) :=
  StructAlg.unitInverseRational (TruncatedSkewPolynomialAlgebras.tensor m n K g hg hdeg)

/-- Temperley-Lieb algebra inverse (M003664), `x ↦ x⁻¹` in the Temperley-Lieb algebras (O000257) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def temperleyLiebInverse (n : ℕ) (F : Type*) [Field F] (δ : F) :=
  StructAlg.unitInverseRational (TemperleyLiebAlgebras.tensor n F δ)

/-- Motzkin algebra inverse (M003665), `x ↦ x⁻¹` in the Motzkin algebras (O000258) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def motzkinInverse (n : ℕ) (F : Type*) [Field F] (x : F) :=
  StructAlg.unitInverseRational (MotzkinAlgebras.tensor n F x)

/-- Brauer algebra inverse (M003666), `x ↦ x⁻¹` in the Brauer algebras (O000259) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def brauerInverse (n : ℕ) (F : Type*) [Field F] (δ : F) :=
  StructAlg.unitInverseRational (BrauerAlgebras.tensor n F δ)

/-- Partition algebra inverse (M003667), `x ↦ x⁻¹` in the partition algebras (O000260) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def partitionAlgebraInverse (n : ℕ) (F : Type*) [Field F] (δ : F) :=
  StructAlg.unitInverseRational (PartitionAlgebras.tensor n F δ)

/-- Iwahori-Hecke algebra inverse (M003668), `x ↦ x⁻¹` in the Iwahori-Hecke algebras of finite Coxeter groups (O000261) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def iwahoriHeckeInverse {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] (q : F) :=
  StructAlg.unitInverseRational (IwahoriHeckeAlgebras.tensor cs e F q)

/-- Schur algebra inverse (M003669), `x ↦ x⁻¹` in the schur algebras (O000263) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def schurAlgebraInverse (n r : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (SchurAlgebras.tensor n r F)

/-- 0-Schur algebra inverse (M003670), `x ↦ x⁻¹` in the 0-Schur algebras (O000264) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def zeroSchurInverse (n r : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (ZeroSchurAlgebras.tensor n r F)

/-- Type A preprojective algebra inverse (M003671), `x ↦ x⁻¹` in the preprojective algebras of type A (O000266) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def preprojectiveTypeAInverse (n : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (PreprojectiveAlgebrasTypeA.tensor n F)

/-- Beilinson algebra inverse (M003672), `x ↦ x⁻¹` in the Beilinson algebras (O000267) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def beilinsonInverse (ℓ m : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (BeilinsonAlgebras.tensor ℓ m F)

/-- Split radical-square-zero algebra inverse (M003673), `x ↦ x⁻¹` in the split associative algebras with radical square zero (O000272) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def radicalSquareZeroMatrixFactorInverse (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (RadicalSquareZeroAlgebrasMatrixFactors.tensor t b M F)

/-- Deformed Fomin-Kirillov algebra inverse (M003674), `x ↦ x⁻¹` in the PBW deformations of the Fomin-Kirillov algebra E_3 (O000274) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def fominKirillovE3DeformationInverse (F : Type*) [Field F] (α₁ α₂ : F) :=
  StructAlg.unitInverseRational (FominKirillovE3Deformations.tensor F α₁ α₂)

/-- Tetrahedral Nichols algebra inverse (M003675), `x ↦ x⁻¹` in the Nichols algebra of the tetrahedral rack (O000275) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def tetrahedralNicholsInverse (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (TetrahedralNicholsAlgebra.tensor F)

/-- Twisted Drinfeld double inverse (M003676), `x ↦ x⁻¹` in the twisted Drinfeld doubles of finite groups (O000276) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def twistedDrinfeldDoubleInverse (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :=
  StructAlg.unitInverseRational (TwistedDrinfeldDoubles.tensor G N e F ω)

/-- Restricted Heisenberg enveloping algebra inverse (M003677), `x ↦ x⁻¹` in the restricted enveloping algebras of Heisenberg Lie algebras (O000279) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def restrictedHeisenbergEnvelopingInverse (m p : ℕ) (F : Type*) [Field F] [CharP F p] :=
  StructAlg.unitInverseRational (RestrictedEnvelopingAlgebrasHeisenberg.tensor m p F)

/-- Restricted sl2 enveloping algebra inverse (M003678), `x ↦ x⁻¹` in the restricted enveloping algebras of sl2 (O000280) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def restrictedSl2EnvelopingInverse (p : ℕ) (F : Type*) [Field F] [CharP F p] :=
  StructAlg.unitInverseRational (RestrictedEnvelopingAlgebrasSl2.tensor p F)

/-- Hamming Bose-Mesner algebra inverse (M003679), `x ↦ x⁻¹` in the Bose-Mesner algebras of the Hamming schemes (O000283) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def hammingBoseMesnerInverse (n q : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (HammingSchemeBoseMesnerAlgebras.tensor n q F)

/-- Hamming Terwilliger algebra inverse (M003680), `x ↦ x⁻¹` in the Terwilliger algebras of the Hamming schemes (O000284) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def hammingTerwilligerInverse (n q : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (HammingTerwilligerAlgebras.tensor n q F)

/-- Partial cyclic shift monoid algebra inverse (M003681), `x ↦ x⁻¹` in the partial cyclic shift monoid algebras (O000291) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def partialCyclicShiftMonoidInverse (n : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (PartialCyclicShiftMonoidAlgebras.tensor n F)

/-- Line-arrangement face semigroup algebra inverse (M003682), `x ↦ x⁻¹` in the face semigroup algebras of central line arrangements (O000293) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def lineArrangementFaceInverse (c : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (FaceSemigroupAlgebrasLineArrangements.tensor c F)

/-- Kiselman monoid algebra inverse (M003683), `x ↦ x⁻¹` in the Kiselman monoid algebras (O000297) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def kiselmanMonoidInverse (n : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (KiselmanMonoidAlgebras.tensor n F)

/-- Solomon-Tits algebra inverse (M003684), `x ↦ x⁻¹` in the Solomon-Tits algebras of type A (O000298) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def solomonTitsInverse (n : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (SolomonTitsAlgebras.tensor n F)

/-- A1 Verlinde fusion algebra inverse (M003685), `x ↦ x⁻¹` in the Verlinde fusion algebras of type A1 (O000299) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def verlindeA1FusionInverse (k : ℕ) (F : Type*) [Field F] :=
  StructAlg.unitInverseRational (VerlindeFusionAlgebrasA1.tensor k F)

/-- Linearized polynomial inverse (M003686), `x ↦ x⁻¹` in the algebras of linearized polynomials (O000385) over a field: the
coordinates `L_x⁻¹ e` of the inverse of the generic element `x` in the basis of the algebra, as
rational functions of its coordinates, where `L_x` is the matrix of left multiplication by `x`
and `e` the coordinates of the identity. -/
noncomputable def linearizedPolynomialInverse (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) :=
  StructAlg.unitInverseRational (LinearizedPolynomialAlgebras.tensor m K g)

/-- Inverse in finite-dimensional polynomial quotients (M003687), `x ↦ x⁻¹` in the finite-dimensional quotients of polynomial rings (O000114): the coordinates of
the inverse of the generic element in the basis `b`, which for the record is the basis of standard monomials (a parameter, as for
the squaring map), as rational functions of its coordinates. -/
noncomputable def inverseInFiniteDimensionalPolynomialQuotients (r : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin r) K)) {d : ℕ}
    (b : Basis (Fin d) K (FiniteDimensionalPolynomialQuotients r K I)) :
    Fin d → StraightLine.Division.RatFun d K :=
  inverseRational b

/-- ML-KEM ring inverse (M003688), `x ↦ x⁻¹` in the ML-KEM polynomial ring (O000382): the coordinates of
the inverse of the generic element in the basis `1, X, …, X^255`, as rational functions of its coordinates. -/
noncomputable def mlKemRingInverse  :
    Fin 256 → StraightLine.Division.RatFun 256 (ZMod 3329) :=
  inverseRational MlKemPolynomialRing.basis

/-- ML-DSA ring inverse (M003689), `x ↦ x⁻¹` in the ML-DSA polynomial ring (O000383): the coordinates of
the inverse of the generic element in the basis `1, X, …, X^255`, as rational functions of its coordinates. -/
noncomputable def mlDsaRingInverse  :
    Fin 256 → StraightLine.Division.RatFun 256 (ZMod 8380417) :=
  inverseRational MlDsaPolynomialRing.basis

end Catalogue
