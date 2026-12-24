import Catalogue.NaturalMaps.UnitInverses
import Catalogue.Support.PolynomialCrypto
import Catalogue.Properties.Lemmas
import Catalogue.Properties.Support.StructAlgRings
import Catalogue.Properties.BeilinsonAlgebras
import Catalogue.Properties.BrauerAlgebras
import Catalogue.Properties.FaceSemigroupAlgebrasLineArrangements
import Catalogue.Properties.FominKirillovE3Deformations
import Catalogue.Properties.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.HammingTerwilligerAlgebras
import Catalogue.Properties.IwahoriHeckeAlgebras
import Catalogue.Properties.KiselmanMonoidAlgebras
import Catalogue.Properties.LinearizedPolynomialAlgebras
import Catalogue.Properties.MotzkinAlgebras
import Catalogue.Properties.PartialCyclicShiftMonoidAlgebras
import Catalogue.Properties.PartitionAlgebras
import Catalogue.Properties.PreprojectiveAlgebrasTypeA
import Catalogue.Properties.PrimaryMatrixCentralizerAlgebras
import Catalogue.Properties.RestrictedEnvelopingAlgebrasHeisenberg
import Catalogue.Properties.RestrictedEnvelopingAlgebrasSl2
import Catalogue.Properties.SchurAlgebras
import Catalogue.Properties.SolomonTitsAlgebras
import Catalogue.Properties.TemperleyLiebAlgebras
import Catalogue.Properties.TetrahedralNicholsAlgebra
import Catalogue.Properties.TruncatedSkewPolynomialAlgebras
import Catalogue.Properties.TwistedDrinfeldDoubles
import Catalogue.Properties.VerlindeFusionAlgebrasA1
import Catalogue.Properties.ZeroSchurAlgebras

/-! Checks of the inverse maps against their records: the generic element times the element whose
coordinates are the rational inverse has the coordinates of the identity, wherever the algebra is known to be
unital in Lean (for all parameters, or for the small parameters that the properties modules check). -/

namespace Catalogue.Tests.UnitInverses

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The rational map of M003660 is a right inverse for the product of O000107 where the algebra is
unital (`PrimaryMatrixCentralizerAlgebras.isUnital`): the generic element times it is the identity. -/
example (K : Type*) [Field K] (g : K[X]) (d r : ℕ) (parts : Fin r → ℕ) (hmon : g.Monic) (hdeg : g.natDegree = d) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((PrimaryMatrixCentralizerAlgebras.tensor K g d r parts) i j o) *
      StraightLine.Division.vars _ _ i * inverseInCentralizerAlgebrasOfPrimaryMatrices K g d r parts j =
        algebraMap _ _ (StructAlg.identityCoords (PrimaryMatrixCentralizerAlgebras.tensor K g d r parts) o) :=
  StructAlg.mul_unitInverseRational (PrimaryMatrixCentralizerAlgebras.isUnital K hmon hdeg r parts)

/-- The rational map of M003661 is a right inverse for the product of O000120 whenever the algebra
is unital: the generic element times it is the identity. -/
example (r : ℕ) (K : Type*) [Field K] [DecidableEq K] (F : MvPolynomial (Fin r) K) (h : _root_.IsUnital (ApolarAlgebras r K F)) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((ApolarAlgebras.tensor r K F) i j o) *
      StraightLine.Division.vars _ _ i * apolarAlgebraInverse r K F j =
        algebraMap _ _ (StructAlg.identityCoords (ApolarAlgebras.tensor r K F) o) :=
  StructAlg.mul_unitInverseRational h

/-- The rational map of M003662 is a right inverse for the product of O000121 for `H^*(Gr(2, 4))`
over `𝔽_3`, whose basis element `σ_∅` of index `0` is the identity. -/
example :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((GrassmannianCohomologyAlgebras.tensor 2 4 (ZMod 3)) i j o) *
      StraightLine.Division.vars _ _ i * grassmannianCohomologyInverse 2 4 (ZMod 3) j =
        algebraMap _ _ (StructAlg.identityCoords (GrassmannianCohomologyAlgebras.tensor 2 4 (ZMod 3)) o) :=
  StructAlg.mul_unitInverseRational (StructAlg.isUnital_of_tensor ⟨0, by decide⟩
    (by decide +kernel) (by decide +kernel))

/-- The rational map of M003663 is a right inverse for the product of O000123 where the algebra is
unital (`TruncatedSkewPolynomialAlgebras.isUnital`): the generic element times it is the identity. -/
example (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((TruncatedSkewPolynomialAlgebras.tensor m n K g hg hdeg) i j o) *
      StraightLine.Division.vars _ _ i * truncatedSkewPolynomialInverse m n K g hg hdeg j =
        algebraMap _ _ (StructAlg.identityCoords (TruncatedSkewPolynomialAlgebras.tensor m n K g hg hdeg) o) :=
  StructAlg.mul_unitInverseRational (TruncatedSkewPolynomialAlgebras.isUnital m n K g hg hdeg)

/-- The rational map of M003664 is a right inverse for the product of O000257 where the algebra is
unital (`TemperleyLiebAlgebras.isUnital_of_le`): the generic element times it is the identity. -/
example (n : ℕ) (hn : n ≤ 4) (F : Type*) [Field F] (δ : F) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((TemperleyLiebAlgebras.tensor n F δ) i j o) *
      StraightLine.Division.vars _ _ i * temperleyLiebInverse n F δ j =
        algebraMap _ _ (StructAlg.identityCoords (TemperleyLiebAlgebras.tensor n F δ) o) :=
  StructAlg.mul_unitInverseRational (TemperleyLiebAlgebras.isUnital_of_le hn F δ)

/-- The rational map of M003665 is a right inverse for the product of O000258 where the algebra is
unital (`MotzkinAlgebras.isUnital_of_le`): the generic element times it is the identity. -/
example (n : ℕ) (hn : n ≤ 2) (F : Type*) [Field F] (x : F) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((MotzkinAlgebras.tensor n F x) i j o) *
      StraightLine.Division.vars _ _ i * motzkinInverse n F x j =
        algebraMap _ _ (StructAlg.identityCoords (MotzkinAlgebras.tensor n F x) o) :=
  StructAlg.mul_unitInverseRational (MotzkinAlgebras.isUnital_of_le hn F x)

/-- The rational map of M003666 is a right inverse for the product of O000259 where the algebra is
unital (`BrauerAlgebras.isUnital_of_le`): the generic element times it is the identity. -/
example (n : ℕ) (hn : n ≤ 3) (F : Type*) [Field F] (δ : F) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((BrauerAlgebras.tensor n F δ) i j o) *
      StraightLine.Division.vars _ _ i * brauerInverse n F δ j =
        algebraMap _ _ (StructAlg.identityCoords (BrauerAlgebras.tensor n F δ) o) :=
  StructAlg.mul_unitInverseRational (BrauerAlgebras.isUnital_of_le hn F δ)

/-- The rational map of M003667 is a right inverse for the product of O000260 where the algebra is
unital (`PartitionAlgebras.isUnital_of_le`): the generic element times it is the identity. -/
example (n : ℕ) (hn : n ≤ 2) (F : Type*) [Field F] (δ : F) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((PartitionAlgebras.tensor n F δ) i j o) *
      StraightLine.Division.vars _ _ i * partitionAlgebraInverse n F δ j =
        algebraMap _ _ (StructAlg.identityCoords (PartitionAlgebras.tensor n F δ) o) :=
  StructAlg.mul_unitInverseRational (PartitionAlgebras.isUnital_of_le hn F δ)

/-- The rational map of M003668 is a right inverse for the product of O000261 where the algebra is
unital (`IwahoriHeckeAlgebras.isUnital`): the generic element times it is the identity. -/
example {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] (q : F) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((IwahoriHeckeAlgebras.tensor cs e F q) i j o) *
      StraightLine.Division.vars _ _ i * iwahoriHeckeInverse cs e F q j =
        algebraMap _ _ (StructAlg.identityCoords (IwahoriHeckeAlgebras.tensor cs e F q) o) :=
  StructAlg.mul_unitInverseRational (IwahoriHeckeAlgebras.isUnital cs e F q)

/-- The rational map of M003669 is a right inverse for the product of O000263 where the algebra is
unital (`SchurAlgebras.isUnital_small`): the generic element times it is the identity. -/
example (n r : ℕ) (h : (n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((SchurAlgebras.tensor n r F) i j o) *
      StraightLine.Division.vars _ _ i * schurAlgebraInverse n r F j =
        algebraMap _ _ (StructAlg.identityCoords (SchurAlgebras.tensor n r F) o) :=
  StructAlg.mul_unitInverseRational (SchurAlgebras.isUnital_small h F)

/-- The rational map of M003670 is a right inverse for the product of O000264 where the algebra is
unital (`ZeroSchurAlgebras.isUnital_small`): the generic element times it is the identity. -/
example (n r : ℕ) (h : (n, r) ∈ [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)]) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((ZeroSchurAlgebras.tensor n r F) i j o) *
      StraightLine.Division.vars _ _ i * zeroSchurInverse n r F j =
        algebraMap _ _ (StructAlg.identityCoords (ZeroSchurAlgebras.tensor n r F) o) :=
  StructAlg.mul_unitInverseRational (ZeroSchurAlgebras.isUnital_small h F)

/-- The rational map of M003671 is a right inverse for the product of O000266 where the algebra is
unital (`PreprojectiveAlgebrasTypeA.isUnital`): the generic element times it is the identity. -/
example (n : ℕ) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((PreprojectiveAlgebrasTypeA.tensor n F) i j o) *
      StraightLine.Division.vars _ _ i * preprojectiveTypeAInverse n F j =
        algebraMap _ _ (StructAlg.identityCoords (PreprojectiveAlgebrasTypeA.tensor n F) o) :=
  StructAlg.mul_unitInverseRational (PreprojectiveAlgebrasTypeA.isUnital n F)

/-- The rational map of M003672 is a right inverse for the product of O000267 where the algebra is
unital (`BeilinsonAlgebras.isUnital`): the generic element times it is the identity. -/
example (ℓ m : ℕ) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((BeilinsonAlgebras.tensor ℓ m F) i j o) *
      StraightLine.Division.vars _ _ i * beilinsonInverse ℓ m F j =
        algebraMap _ _ (StructAlg.identityCoords (BeilinsonAlgebras.tensor ℓ m F) o) :=
  StructAlg.mul_unitInverseRational (BeilinsonAlgebras.isUnital ℓ m F)

/-- The rational map of M003673 is a right inverse for the product of O000272 for one block of size
one with one arrow, `𝔽_3[a]/(a^2)`, whose basis element of index `0` is the identity. -/
example :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((RadicalSquareZeroAlgebrasMatrixFactors.tensor 1 ![1] ![![1]] (ZMod 3)) i j o) *
      StraightLine.Division.vars _ _ i * radicalSquareZeroMatrixFactorInverse 1 ![1] ![![1]] (ZMod 3) j =
        algebraMap _ _ (StructAlg.identityCoords (RadicalSquareZeroAlgebrasMatrixFactors.tensor 1 ![1] ![![1]] (ZMod 3)) o) :=
  StructAlg.mul_unitInverseRational (StructAlg.isUnital_of_tensor ⟨0, by decide⟩
    (by decide +kernel) (by decide +kernel))

/-- The rational map of M003674 is a right inverse for the product of O000274 where the algebra is
unital (`FominKirillovE3Deformations.isUnital`): the generic element times it is the identity. -/
example (F : Type*) [Field F] (α₁ α₂ : F) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((FominKirillovE3Deformations.tensor F α₁ α₂) i j o) *
      StraightLine.Division.vars _ _ i * fominKirillovE3DeformationInverse F α₁ α₂ j =
        algebraMap _ _ (StructAlg.identityCoords (FominKirillovE3Deformations.tensor F α₁ α₂) o) :=
  StructAlg.mul_unitInverseRational (FominKirillovE3Deformations.isUnital F α₁ α₂)

/-- The rational map of M003675 is a right inverse for the product of O000275 where the algebra is
unital (`TetrahedralNicholsAlgebra.isUnital`): the generic element times it is the identity. -/
example (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((TetrahedralNicholsAlgebra.tensor F) i j o) *
      StraightLine.Division.vars _ _ i * tetrahedralNicholsInverse F j =
        algebraMap _ _ (StructAlg.identityCoords (TetrahedralNicholsAlgebra.tensor F) o) :=
  StructAlg.mul_unitInverseRational (TetrahedralNicholsAlgebra.isUnital F)

/-- The rational map of M003676 is a right inverse for the product of O000276 where the algebra is
unital (`TwistedDrinfeldDoubles.isUnital`): the generic element times it is the identity. -/
example (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) (hn1 : ∀ a b, ω 1 a b = 1) (hn2 : ∀ a b, ω a 1 b = 1) (hn3 : ∀ a b, ω a b 1 = 1) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((TwistedDrinfeldDoubles.tensor G N e F ω) i j o) *
      StraightLine.Division.vars _ _ i * twistedDrinfeldDoubleInverse G N e F ω j =
        algebraMap _ _ (StructAlg.identityCoords (TwistedDrinfeldDoubles.tensor G N e F ω) o) :=
  StructAlg.mul_unitInverseRational (TwistedDrinfeldDoubles.isUnital G N e F ω hn1 hn2 hn3)

/-- The rational map of M003677 is a right inverse for the product of O000279 where the algebra is
unital (`RestrictedEnvelopingAlgebrasHeisenberg.isUnital`): the generic element times it is the identity. -/
example (m p : ℕ) (hp : 0 < p) (F : Type*) [Field F] [CharP F p] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((RestrictedEnvelopingAlgebrasHeisenberg.tensor m p F) i j o) *
      StraightLine.Division.vars _ _ i * restrictedHeisenbergEnvelopingInverse m p F j =
        algebraMap _ _ (StructAlg.identityCoords (RestrictedEnvelopingAlgebrasHeisenberg.tensor m p F) o) :=
  StructAlg.mul_unitInverseRational (RestrictedEnvelopingAlgebrasHeisenberg.isUnital m hp F)

/-- The rational map of M003678 is a right inverse for the product of O000280 where the algebra is
unital (`RestrictedEnvelopingAlgebrasSl2.isUnital`): the generic element times it is the identity. -/
example (p : ℕ) (hp : 0 < p) (F : Type*) [Field F] [CharP F p] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((RestrictedEnvelopingAlgebrasSl2.tensor p F) i j o) *
      StraightLine.Division.vars _ _ i * restrictedSl2EnvelopingInverse p F j =
        algebraMap _ _ (StructAlg.identityCoords (RestrictedEnvelopingAlgebrasSl2.tensor p F) o) :=
  StructAlg.mul_unitInverseRational (RestrictedEnvelopingAlgebrasSl2.isUnital hp F)

/-- The rational map of M003679 is a right inverse for the product of O000283 where the algebra is
unital (`HammingSchemeBoseMesnerAlgebras.isUnital`): the generic element times it is the identity. -/
example (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((HammingSchemeBoseMesnerAlgebras.tensor n q F) i j o) *
      StraightLine.Division.vars _ _ i * hammingBoseMesnerInverse n q F j =
        algebraMap _ _ (StructAlg.identityCoords (HammingSchemeBoseMesnerAlgebras.tensor n q F) o) :=
  StructAlg.mul_unitInverseRational (HammingSchemeBoseMesnerAlgebras.isUnital n q hq F)

/-- The rational map of M003680 is a right inverse for the product of O000284 where the algebra is
unital (`HammingTerwilligerAlgebras.isUnital_small`): the generic element times it is the identity. -/
example (n q : ℕ) (hq : 2 ≤ q) (h : (n, q) ∈ [(1, 2), (1, 3), (2, 2)]) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((HammingTerwilligerAlgebras.tensor n q F) i j o) *
      StraightLine.Division.vars _ _ i * hammingTerwilligerInverse n q F j =
        algebraMap _ _ (StructAlg.identityCoords (HammingTerwilligerAlgebras.tensor n q F) o) :=
  StructAlg.mul_unitInverseRational (HammingTerwilligerAlgebras.isUnital_small hq h F)

/-- The rational map of M003681 is a right inverse for the product of O000291 where the algebra is
unital (`PartialCyclicShiftMonoidAlgebras.isUnital`): the generic element times it is the identity. -/
example (n : ℕ) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((PartialCyclicShiftMonoidAlgebras.tensor n F) i j o) *
      StraightLine.Division.vars _ _ i * partialCyclicShiftMonoidInverse n F j =
        algebraMap _ _ (StructAlg.identityCoords (PartialCyclicShiftMonoidAlgebras.tensor n F) o) :=
  StructAlg.mul_unitInverseRational (PartialCyclicShiftMonoidAlgebras.isUnital n F)

/-- The rational map of M003682 is a right inverse for the product of O000293 where the algebra is
unital (`FaceSemigroupAlgebrasLineArrangements.isUnital`): the generic element times it is the identity. -/
example (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((FaceSemigroupAlgebrasLineArrangements.tensor c F) i j o) *
      StraightLine.Division.vars _ _ i * lineArrangementFaceInverse c F j =
        algebraMap _ _ (StructAlg.identityCoords (FaceSemigroupAlgebrasLineArrangements.tensor c F) o) :=
  StructAlg.mul_unitInverseRational (FaceSemigroupAlgebrasLineArrangements.isUnital c hc F)

/-- The rational map of M003683 is a right inverse for the product of O000297 where the algebra is
unital (`KiselmanMonoidAlgebras.isUnital`): the generic element times it is the identity. -/
example (n : ℕ) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((KiselmanMonoidAlgebras.tensor n F) i j o) *
      StraightLine.Division.vars _ _ i * kiselmanMonoidInverse n F j =
        algebraMap _ _ (StructAlg.identityCoords (KiselmanMonoidAlgebras.tensor n F) o) :=
  StructAlg.mul_unitInverseRational (KiselmanMonoidAlgebras.isUnital n F)

/-- The rational map of M003684 is a right inverse for the product of O000298 where the algebra is
unital (`SolomonTitsAlgebras.isUnital`): the generic element times it is the identity. -/
example (n : ℕ) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((SolomonTitsAlgebras.tensor n F) i j o) *
      StraightLine.Division.vars _ _ i * solomonTitsInverse n F j =
        algebraMap _ _ (StructAlg.identityCoords (SolomonTitsAlgebras.tensor n F) o) :=
  StructAlg.mul_unitInverseRational (SolomonTitsAlgebras.isUnital n F)

/-- The rational map of M003685 is a right inverse for the product of O000299 where the algebra is
unital (`VerlindeFusionAlgebrasA1.isUnital`): the generic element times it is the identity. -/
example (k : ℕ) (F : Type*) [Field F] :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((VerlindeFusionAlgebrasA1.tensor k F) i j o) *
      StraightLine.Division.vars _ _ i * verlindeA1FusionInverse k F j =
        algebraMap _ _ (StructAlg.identityCoords (VerlindeFusionAlgebrasA1.tensor k F) o) :=
  StructAlg.mul_unitInverseRational (VerlindeFusionAlgebrasA1.isUnital k F)

/-- The rational map of M003686 is a right inverse for the product of O000385 where the algebra is
unital (`LinearizedPolynomialAlgebras.isUnital`): the generic element times it is the identity. -/
example (m : ℕ) (hm : 0 < m) (K : Type*) [Field K] [Fintype K] (g : K[X]) (hmon : g.Monic) (hdeg : g.natDegree = m) :
    ∀ o, ∑ i, ∑ j, algebraMap _ _ ((LinearizedPolynomialAlgebras.tensor m K g) i j o) *
      StraightLine.Division.vars _ _ i * linearizedPolynomialInverse m K g j =
        algebraMap _ _ (StructAlg.identityCoords (LinearizedPolynomialAlgebras.tensor m K g) o) :=
  StructAlg.mul_unitInverseRational (LinearizedPolynomialAlgebras.isUnital hm K hmon hdeg)

/-- The rational map of M003687 is a formal inverse for the product of O000114. -/
example (r : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin r) K)) {d : ℕ}
    (b : Basis (Fin d) K (FiniteDimensionalPolynomialQuotients r K I)) :
    coordMul b (StraightLine.Division.RatFun _ _)
      (StraightLine.Division.vars _ _) (inverseInFiniteDimensionalPolynomialQuotients r K I b) = coordOne b _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003688 is a formal inverse for the product of O000382. -/
example  :
    coordMul MlKemPolynomialRing.basis (StraightLine.Division.RatFun _ _)
      (StraightLine.Division.vars _ _) (mlKemRingInverse ) = coordOne MlKemPolynomialRing.basis _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003689 is a formal inverse for the product of O000383. -/
example  :
    coordMul MlDsaPolynomialRing.basis (StraightLine.Division.RatFun _ _)
      (StraightLine.Division.vars _ _) (mlDsaRingInverse ) = coordOne MlDsaPolynomialRing.basis _ :=
  coordMul_vars_inverseRational _

/-- With the ring structure of O000266 proved from its structure tensor, the map M003671 is the inverse
`inverseRational` of the standard basis. -/
example (n : ℕ) (F : Type*) [Field F] :
    inverseRational (StructAlg.basis : Module.Basis _ F (PreprojectiveAlgebrasTypeA n F)) = preprojectiveTypeAInverse n F :=
  StructAlg.inverseRational_eq_of_props (PreprojectiveAlgebrasTypeA.isAssociative n F) (PreprojectiveAlgebrasTypeA.isUnital n F)

/-- With the ring structure of O000267 proved from its structure tensor, the map M003672 is the inverse
`inverseRational` of the standard basis. -/
example (ℓ m : ℕ) (F : Type*) [Field F] :
    inverseRational (StructAlg.basis : Module.Basis _ F (BeilinsonAlgebras ℓ m F)) = beilinsonInverse ℓ m F :=
  StructAlg.inverseRational_eq_of_props (BeilinsonAlgebras.isAssociative ℓ m F) (BeilinsonAlgebras.isUnital ℓ m F)

/-- With the ring structure of O000291 proved from its structure tensor, the map M003681 is the inverse
`inverseRational` of the standard basis. -/
example (n : ℕ) (F : Type*) [Field F] :
    inverseRational (StructAlg.basis : Module.Basis _ F (PartialCyclicShiftMonoidAlgebras n F)) = partialCyclicShiftMonoidInverse n F :=
  StructAlg.inverseRational_eq_of_props (PartialCyclicShiftMonoidAlgebras.isAssociative n F) (PartialCyclicShiftMonoidAlgebras.isUnital n F)

/-- With the ring structure of O000298 proved from its structure tensor, the map M003684 is the inverse
`inverseRational` of the standard basis. -/
example (n : ℕ) (F : Type*) [Field F] :
    inverseRational (StructAlg.basis : Module.Basis _ F (SolomonTitsAlgebras n F)) = solomonTitsInverse n F :=
  StructAlg.inverseRational_eq_of_props (SolomonTitsAlgebras.isAssociative n F) (SolomonTitsAlgebras.isUnital n F)

/-- With the ring structure of O000299 proved from its structure tensor, the map M003685 is the inverse
`inverseRational` of the standard basis. -/
example (k : ℕ) (F : Type*) [Field F] :
    inverseRational (StructAlg.basis : Module.Basis _ F (VerlindeFusionAlgebrasA1 k F)) = verlindeA1FusionInverse k F :=
  StructAlg.inverseRational_eq_of_props (VerlindeFusionAlgebrasA1.isAssociative k F) (VerlindeFusionAlgebrasA1.isUnital k F)

end Catalogue.Tests.UnitInverses
