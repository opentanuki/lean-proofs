import Catalogue.Properties.Lemmas
import Catalogue.Support.StructAlgInverse
import Catalogue.Properties.PreprojectiveAlgebrasTypeA
import Catalogue.Properties.BeilinsonAlgebras
import Catalogue.Properties.PartialCyclicShiftMonoidAlgebras
import Catalogue.Properties.FaceSemigroupAlgebrasLineArrangements
import Catalogue.Properties.SolomonTitsAlgebras
import Catalogue.Properties.VerlindeFusionAlgebrasA1

/-! `Ring` and `Algebra` instances on algebras given by structure constants, proved from the
associativity and unitality of their structure tensors.

* `StructAlg.ringOfProps`: the ring structure of an associative unital `StructAlg F T`, with the
  identity `StructAlg.identityCoords T`, and `StructAlg.algebraOfProps` its algebra structure over
  the base field.
* `StructAlg.inverseRational_eq_of_props`: in this ring, `inverseRational` of the standard basis is
  `StructAlg.unitInverseRational T`, the definition of the inverse maps from the structure tensor.
* Instances for the families whose associativity and unitality are proved for all parameters and
  that have no ring instance elsewhere: the preprojective algebras of type A (O000266), the
  Beilinson algebras (O000267), the partial cyclic shift monoid algebras (O000291), the face
  semigroup algebras of central line arrangements (O000293), the Solomon-Tits algebras (O000298),
  and the Verlinde fusion algebras of type A1 (O000299). The other algebras of the area with such
  proofs have ring instances in their properties modules (O000107, O000123, O000274, O000275,
  O000283, O000385, and O000261 for `q = 1`). -/

namespace Catalogue

open OpenTanuki Properties

namespace StructAlg

variable {F : Type*} [Field F] {d : ℕ} {T : Tensor d d d F}

/-- The ring structure of an associative unital `StructAlg F T`, whose identity is
`identityCoords T`. -/
noncomputable abbrev ringOfProps (ha : IsAssociative (StructAlg F T))
    (hu : Properties.IsUnital (StructAlg F T)) : Ring (StructAlg F T) :=
  StructAlg.ring (equivFun.symm (identityCoords T)) (fun x => (identityCoords_spec hu x).1)
    (fun x => (identityCoords_spec hu x).2) (isAssociative_iff.1 ha)

/-- The algebra structure over `F` of the ring `ringOfProps`. -/
noncomputable abbrev algebraOfProps (ha : IsAssociative (StructAlg F T))
    (hu : Properties.IsUnital (StructAlg F T)) :
    @Algebra F (StructAlg F T) _ (ringOfProps ha hu).toSemiring :=
  letI := ringOfProps ha hu
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- In the ring `ringOfProps`, the rational inverse of the standard basis is
`unitInverseRational T`. -/
theorem inverseRational_eq_of_props (ha : IsAssociative (StructAlg F T))
    (hu : Properties.IsUnital (StructAlg F T)) :
    letI := ringOfProps ha hu
    letI := algebraOfProps ha hu
    Catalogue.inverseRational (StructAlg.basis : Module.Basis (Fin d) F (StructAlg F T)) =
      unitInverseRational T :=
  inverseRational_eq_unitInverseRational _ _ _ _

end StructAlg

/-- The preprojective algebra `Π(A_n)` is a ring. -/
noncomputable instance (n : ℕ) (F : Type*) [Field F] : Ring (PreprojectiveAlgebrasTypeA n F) :=
  StructAlg.ringOfProps (PreprojectiveAlgebrasTypeA.isAssociative n F)
    (PreprojectiveAlgebrasTypeA.isUnital n F)

/-- The preprojective algebra `Π(A_n)` is an algebra over `F`. -/
noncomputable instance (n : ℕ) (F : Type*) [Field F] : Algebra F (PreprojectiveAlgebrasTypeA n F) :=
  StructAlg.algebraOfProps (PreprojectiveAlgebrasTypeA.isAssociative n F)
    (PreprojectiveAlgebrasTypeA.isUnital n F)

/-- The Beilinson algebra `B(ℓ, m)` is a ring. -/
noncomputable instance (ℓ m : ℕ) (F : Type*) [Field F] : Ring (BeilinsonAlgebras ℓ m F) :=
  StructAlg.ringOfProps (BeilinsonAlgebras.isAssociative ℓ m F) (BeilinsonAlgebras.isUnital ℓ m F)

/-- The Beilinson algebra `B(ℓ, m)` is an algebra over `F`. -/
noncomputable instance (ℓ m : ℕ) (F : Type*) [Field F] : Algebra F (BeilinsonAlgebras ℓ m F) :=
  StructAlg.algebraOfProps (BeilinsonAlgebras.isAssociative ℓ m F)
    (BeilinsonAlgebras.isUnital ℓ m F)

/-- The partial cyclic shift monoid algebra `F[PCS_n]` is a ring. -/
noncomputable instance (n : ℕ) (F : Type*) [Field F] :
    Ring (PartialCyclicShiftMonoidAlgebras n F) :=
  StructAlg.ringOfProps (PartialCyclicShiftMonoidAlgebras.isAssociative n F)
    (PartialCyclicShiftMonoidAlgebras.isUnital n F)

/-- The partial cyclic shift monoid algebra `F[PCS_n]` is an algebra over `F`. -/
noncomputable instance (n : ℕ) (F : Type*) [Field F] :
    Algebra F (PartialCyclicShiftMonoidAlgebras n F) :=
  StructAlg.algebraOfProps (PartialCyclicShiftMonoidAlgebras.isAssociative n F)
    (PartialCyclicShiftMonoidAlgebras.isUnital n F)

/-- The face semigroup algebra of a central arrangement of `c ≥ 2` lines is a ring. -/
noncomputable instance (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    Ring (FaceSemigroupAlgebrasLineArrangements c hc F) :=
  StructAlg.ringOfProps (FaceSemigroupAlgebrasLineArrangements.isAssociative c hc F)
    (FaceSemigroupAlgebrasLineArrangements.isUnital c hc F)

/-- The face semigroup algebra of a central arrangement of `c ≥ 2` lines is an algebra over `F`. -/
noncomputable instance (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    Algebra F (FaceSemigroupAlgebrasLineArrangements c hc F) :=
  StructAlg.algebraOfProps (FaceSemigroupAlgebrasLineArrangements.isAssociative c hc F)
    (FaceSemigroupAlgebrasLineArrangements.isUnital c hc F)

/-- The Solomon-Tits algebra `Σ_n` is a ring. -/
noncomputable instance (n : ℕ) (F : Type*) [Field F] : Ring (SolomonTitsAlgebras n F) :=
  StructAlg.ringOfProps (SolomonTitsAlgebras.isAssociative n F) (SolomonTitsAlgebras.isUnital n F)

/-- The Solomon-Tits algebra `Σ_n` is an algebra over `F`. -/
noncomputable instance (n : ℕ) (F : Type*) [Field F] : Algebra F (SolomonTitsAlgebras n F) :=
  StructAlg.algebraOfProps (SolomonTitsAlgebras.isAssociative n F)
    (SolomonTitsAlgebras.isUnital n F)

/-- The Verlinde fusion algebra `V_k(sl_2)` is a ring. -/
noncomputable instance (k : ℕ) (F : Type*) [Field F] : Ring (VerlindeFusionAlgebrasA1 k F) :=
  StructAlg.ringOfProps (VerlindeFusionAlgebrasA1.isAssociative k F)
    (VerlindeFusionAlgebrasA1.isUnital k F)

/-- The Verlinde fusion algebra `V_k(sl_2)` is an algebra over `F`. -/
noncomputable instance (k : ℕ) (F : Type*) [Field F] : Algebra F (VerlindeFusionAlgebrasA1 k F) :=
  StructAlg.algebraOfProps (VerlindeFusionAlgebrasA1.isAssociative k F)
    (VerlindeFusionAlgebrasA1.isUnital k F)

end Catalogue
