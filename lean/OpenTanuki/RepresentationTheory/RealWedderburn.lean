import OpenTanuki.RepresentationTheory.FrobeniusSchur
import OpenTanuki.RepresentationTheory.CharacterBasis
import Mathlib.Algebra.QuaternionBasis

/-! Real and quaternionic forms of irreducible representations and the real group algebra. -/

namespace OpenTanuki.RepresentationTheory

private theorem star_ofReal (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a

section ScalarForms

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An antilinear involution gives a unique decomposition into a fixed vector and an imaginary
multiple of a fixed vector. -/
theorem realStructure_fixed_decomposition
    (J : V ≃ₛₗ[starRingEnd ℂ] V) (hJ : Function.Involutive J) (x : V) :
    ∃! p : V × V, (J p.1 = p.1 ∧ J p.2 = p.2) ∧ p.1 + Complex.I • p.2 = x := by
  let a := (2 : ℂ)⁻¹
  let u := a • (x + J x)
  let v := -Complex.I • (a • (x - J x))
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have ha : star a = a := by simp [a]
  have hTwo : a * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  have hImag : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hImag' : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  refine ⟨(u, v), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change J (a • (x + J x)) = a • (x + J x)
    rw [map_smulₛₗ, starRingEnd_apply, ha, map_add, hJ, add_comm (J x)]
  · change J (-Complex.I • (a • (x - J x))) = -Complex.I • (a • (x - J x))
    rw [map_smulₛₗ, starRingEnd_apply, star_neg, hI, neg_neg,
      map_smulₛₗ, starRingEnd_apply, ha, map_sub, hJ, ← neg_sub x (J x), smul_neg, smul_neg,
      neg_smul]
  · change a • (x + J x) + Complex.I • (-Complex.I • (a • (x - J x))) = x
    rw [smul_smul, hImag, one_smul, ← smul_add]
    have he : (x + J x) + (x - J x) = (2 : ℂ) • x := by rw [two_smul]; abel
    rw [he, smul_smul, hTwo, one_smul]
  · intro p hp
    obtain ⟨⟨hp₁, hp₂⟩, he⟩ := hp
    have hj := congrArg J he
    rw [map_add, map_smulₛₗ, starRingEnd_apply, hI, hp₁, hp₂, neg_smul] at hj
    apply Prod.ext
    · change p.1 = a • (x + J x)
      have hs : x + J x = (2 : ℂ) • p.1 := by rw [← hj, ← he, two_smul]; abel
      rw [hs, smul_smul, hTwo, one_smul]
    · change p.2 = -Complex.I • (a • (x - J x))
      have hs : x - J x = Complex.I • ((2 : ℂ) • p.2) := by
        rw [← hj, ← he, two_smul, smul_add]
        abel
      rw [hs, smul_comm a Complex.I, smul_smul, hImag', one_smul, smul_smul, hTwo, one_smul]

noncomputable local instance realEndRing : Ring (Module.End ℝ (RestrictScalars ℝ ℂ V)) :=
  @Module.End.instRing ℝ (RestrictScalars ℝ ℂ V) inferInstance inferInstance
    (RestrictScalars.module ℝ ℂ V)

noncomputable local instance realEndAlgebra :
    @Algebra ℝ (Module.End ℝ (RestrictScalars ℝ ℂ V))
      (inferInstance : CommRing ℝ).toCommSemiring realEndRing.toSemiring := by
  exact @Module.End.instAlgebra ℝ ℝ (RestrictScalars ℝ ℂ V) inferInstance inferInstance inferInstance
    (RestrictScalars.module ℝ ℂ V) (RestrictScalars.module ℝ ℂ V)
    inferInstance inferInstance inferInstance

private def conjLinearRestrictReal (J : V ≃ₛₗ[starRingEnd ℂ] V) :
    Module.End ℝ (RestrictScalars ℝ ℂ V) := by
  let e := RestrictScalars.addEquiv ℝ ℂ V
  exact
    { toFun := fun x => e.symm (J (e x))
      map_add' x y := by simp only [map_add]
      map_smul' r x := by
        apply e.injective
        change e (e.symm (J (e (r • x)))) = e (r • e.symm (J (e x)))
        simp only [e, RestrictScalars.addEquiv_map_smul, AddEquiv.apply_symm_apply, map_smulₛₗ]
        exact congrArg (fun c : ℂ => c • J (e x)) (star_ofReal r) }

private noncomputable def quaternionicStructureBasis (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ x, J (J x) = -x) :
    @QuaternionAlgebra.Basis ℝ (Module.End ℝ (RestrictScalars ℝ ℂ V)) inferInstance
      realEndRing (by exact realEndAlgebra) (-1 : ℝ) 0 (-1) where
  i := RestrictScalars.lsmul ℝ ℂ V Complex.I
  j := conjLinearRestrictReal J
  k := (RestrictScalars.lsmul ℝ ℂ V Complex.I) * conjLinearRestrictReal J
  i_mul_i := by
    let X := RestrictScalars.lsmul ℝ ℂ V Complex.I
    have h : X * X = -1 := by
      dsimp only [X]
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    refine h.trans (LinearMap.ext fun x => ?_)
    let e := RestrictScalars.addEquiv ℝ ℂ V
    apply e.injective
    change -(e x) = (((-1 : ℝ) : ℂ)) • e x + (((0 : ℝ) : ℂ)) • e (X x)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, neg_one_smul,
      zero_smul, add_zero]
  j_mul_j := by
    let X := conjLinearRestrictReal J
    have h : X * X = -1 := by
      ext x : 1
      let e := RestrictScalars.addEquiv ℝ ℂ V
      change e.symm (J (J (e x))) = -x
      rw [hJ, map_neg, e.symm_apply_apply]
    refine h.trans (LinearMap.ext fun x => ?_)
    let e := RestrictScalars.addEquiv ℝ ℂ V
    apply e.injective
    change -(e x) = (((-1 : ℝ) : ℂ)) • e x
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  i_mul_j := rfl
  j_mul_i := by
    rw [zero_smul, zero_sub]
    ext x : 1
    let e := RestrictScalars.addEquiv ℝ ℂ V
    change e.symm (J (Complex.I • e x)) = -(e.symm (Complex.I • J (e x)))
    rw [map_smulₛₗ, starRingEnd_apply, show star Complex.I = -Complex.I from Complex.conj_I,
      neg_smul, map_neg]

open scoped Quaternion in
/-- An antilinear automorphism squaring to minus one gives a quaternion action extending complex
scalar multiplication. -/
noncomputable def quaternionicScalarAction (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ x, J (J x) = -x) : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (RestrictScalars ℝ ℂ V) :=
  @QuaternionAlgebra.Basis.liftHom ℝ (Module.End ℝ (RestrictScalars ℝ ℂ V)) inferInstance
    realEndRing (by exact realEndAlgebra) (-1 : ℝ) 0 (-1) (quaternionicStructureBasis J hJ)

open scoped Quaternion in
/-- The quaternion action is given by the four basis operators one, imaginary scalar, the
antilinear automorphism, and their product. -/
theorem quaternionicScalarAction_apply (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ x, J (J x) = -x) (q : ℍ[ℝ]) (x : V) :
    let e := RestrictScalars.addEquiv ℝ ℂ V
    e (quaternionicScalarAction J hJ q (e.symm x)) =
      (q.re : ℂ) • x + (q.imI : ℂ) • (Complex.I • x) +
        (q.imJ : ℂ) • J x + (q.imK : ℂ) • (Complex.I • J x) := rfl

open scoped Quaternion in
/-- The quaternion action from an equivariant antilinear automorphism commutes with the
representation. -/
theorem quaternionicScalarAction_intertwines {G : Type*} [Group G]
    (ρ : Representation ℂ G V) (J : V ≃ₛₗ[starRingEnd ℂ] V) (hJ : ∀ x, J (J x) = -x)
    (h : ∀ g x, J (ρ g x) = ρ g (J x)) (g : G) (q : ℍ[ℝ]) (x : V) :
    let e := RestrictScalars.addEquiv ℝ ℂ V
    ρ g (e (quaternionicScalarAction J hJ q (e.symm x))) =
      e (quaternionicScalarAction J hJ q (e.symm (ρ g x))) := by
  dsimp only
  simp only [quaternionicScalarAction_apply, map_add, map_smul, h]

end ScalarForms

section RealMatrices

open Module

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A conjugate-linear involution has a complex basis of fixed vectors. -/
theorem exists_basis_fixedByRealStructure
    (J : V ≃ₛₗ[starRingEnd ℂ] V) (hJ : Function.Involutive J) :
    ∃ b : Basis (Fin (Module.finrank ℂ V)) ℂ V, ∀ i, J (b i) = b i := by
  classical
  let S : Set V := {x | J x = x}
  have hS : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p, hp, he⟩ := (realStructure_fixed_decomposition J hJ x).exists
    rw [← he]
    exact (Submodule.span ℂ S).add_mem (Submodule.subset_span hp.1)
      ((Submodule.span ℂ S).smul_mem _ (Submodule.subset_span hp.2))
  obtain ⟨T, hT, hspan, hind⟩ := exists_linearIndependent ℂ S
  let b : Basis T ℂ V := Basis.mk hind (by rw [Subtype.range_val, hspan, hS])
  let e := b.indexEquiv (Module.finBasis ℂ V)
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply]
  have hv : b (e.symm i) = (e.symm i : V) := by simp only [b, Basis.mk_apply]
  rw [hv]
  exact hT (e.symm i).2

omit [FiniteDimensional ℂ V] in
private theorem repr_realStructure (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (b : Basis (Fin (Module.finrank ℂ V)) ℂ V) (hb : ∀ i, J (b i) = b i) (x : V) (i) :
    b.repr (J x) i = star (b.repr x i) := by
  classical
  change b.equivFun (J x) i = star (b.equivFun x i)
  have hx : J x = b.equivFun.symm (fun j => star (b.equivFun x j)) := calc
    _ = J (∑ j, b.repr x j • b j) := congrArg J (b.sum_repr x).symm
    _ = _ := by
      simp only [map_sum, map_smulₛₗ, starRingEnd_apply, hb, Basis.equivFun_symm_apply,
        Basis.equivFun_apply]
  rw [hx, LinearEquiv.apply_symm_apply]

/-- An equivariant real structure gives a basis in which every action matrix is real. -/
theorem exists_realMatrixForm (ρ : Representation ℂ G V)
    (J : V ≃ₛₗ[starRingEnd ℂ] V) (hJ : Function.Involutive J)
    (hcomm : ∀ g x, J (ρ g x) = ρ g (J x)) :
    ∃ b : Basis (Fin (Module.finrank ℂ V)) ℂ V,
      ∃ σ : MatrixRep ℝ G (Module.finrank ℂ V), ∀ g,
        Complex.ofRealHom.mapMatrix (σ g) = MatrixRep.ofRepresentation b ρ g := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_fixedByRealStructure J hJ
  let τ := MatrixRep.ofRepresentation b ρ
  let M (g : G) : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℝ :=
    (τ g).map Complex.re
  have hcast (g : G) : Complex.ofRealHom.mapMatrix (M g) = τ g := by
    ext i j
    change ((τ g i j).re : ℂ) = τ g i j
    apply Complex.conj_eq_iff_re.mp
    rw [show τ g i j = b.repr (ρ g (b j)) i from MatrixRep.ofRepresentation_apply b ρ g i j]
    have hj : J (ρ g (b j)) = ρ g (b j) := by rw [hcomm, hb]
    change star (b.repr (ρ g (b j)) i) = _
    rw [← repr_realStructure J b hb, hj]
  have hinj : Function.Injective
      (Complex.ofRealHom.mapMatrix (m := Fin (Module.finrank ℂ V))) :=
    Matrix.map_injective Complex.ofReal_injective
  let σ : MatrixRep ℝ G (Module.finrank ℂ V) :=
    { toFun := M
      map_one' := hinj (by rw [hcast, map_one, map_one])
      map_mul' g h := hinj (by
        change Complex.ofRealHom.mapMatrix (M (g * h)) =
          Complex.ofRealHom.mapMatrix (M g * M h)
        rw [hcast (g * h), τ.map_mul, map_mul (Complex.ofRealHom.mapMatrix), hcast g, hcast h]) }
  exact ⟨b, σ, hcast⟩

end RealMatrices

namespace MatrixRep

variable {G : Type*} [Group G] {d e : ℕ}

/-- The complex conjugate of a matrix representation acts by entrywise conjugation. -/
noncomputable def complexConjugate (ρ : MatrixRep ℂ G d) : MatrixRep ℂ G d :=
  (starRingEnd ℂ).mapMatrix.toMonoidHom.comp ρ

@[simp] theorem complexConjugate_apply (ρ : MatrixRep ℂ G d) (g : G) (i j : Fin d) :
    ρ.complexConjugate g i j = star (ρ g i j) := rfl

@[simp] theorem complexConjugate_complexConjugate (ρ : MatrixRep ℂ G d) :
    ρ.complexConjugate.complexConjugate = ρ := by
  ext g i j
  simp

/-- Coordinatewise conjugation interchanges the two representation actions. -/
theorem complexConjugate_action (ρ : MatrixRep ℂ G d) (g : G) (x : Fin d → ℂ) :
    ρ.complexConjugate.toRepresentation g (star x) = star (ρ.toRepresentation g x) := by
  rw [MatrixRep.toRepresentation_apply, MatrixRep.toRepresentation_apply]
  funext i
  exact (RingHom.map_mulVec (starRingEnd ℂ) (ρ g) x i).symm

private theorem complexConjugate_action' (ρ : MatrixRep ℂ G d) (g : G) (x : Fin d → ℂ) :
    ρ.complexConjugate.toRepresentation g x = star (ρ.toRepresentation g (star x)) := by
  simpa only [star_star] using complexConjugate_action ρ g (star x)

/-- Complex conjugation preserves equivalence of matrix representations. -/
noncomputable def equivComplexConjugates {ρ : MatrixRep ℂ G d} {σ : MatrixRep ℂ G e}
    (φ : ρ.toRepresentation.Equiv σ.toRepresentation) :
    ρ.complexConjugate.toRepresentation.Equiv σ.complexConjugate.toRepresentation :=
  Representation.Equiv.mk
    ((starLinearEquiv ℂ).trans (φ.toLinearEquiv.trans (starLinearEquiv ℂ)))
    fun g => LinearMap.ext fun x => by
      change star (φ (star (ρ.complexConjugate.toRepresentation g x))) =
        σ.complexConjugate.toRepresentation g (star (φ (star x)))
      rw [complexConjugate_action' ρ, star_star, complexConjugate_action' σ, star_star]
      exact congrArg star (LinearMap.congr_fun (φ.isIntertwining' g) (star x))

/-- The conjugate representation is equivalent to the original one precisely when there is an
equivariant conjugate-linear automorphism. -/
theorem complexConjugate_equiv_iff (ρ : MatrixRep ℂ G d) :
    Nonempty (ρ.complexConjugate.toRepresentation.Equiv ρ.toRepresentation) ↔
      ∃ J : (Fin d → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin d → ℂ),
        ∀ g x, J (ρ.toRepresentation g x) = ρ.toRepresentation g (J x) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨(starLinearEquiv ℂ).trans φ.toLinearEquiv, fun g x => ?_⟩
    change φ (star (ρ.toRepresentation g x)) = ρ.toRepresentation g (φ (star x))
    rw [← complexConjugate_action ρ]
    exact LinearMap.congr_fun (φ.isIntertwining' g) (star x)
  · rintro ⟨J, hJ⟩
    refine ⟨Representation.Equiv.mk ((starLinearEquiv ℂ).trans J) fun g =>
      LinearMap.ext fun x => ?_⟩
    change J (star (ρ.complexConjugate.toRepresentation g x)) =
      ρ.toRepresentation g (J (star x))
    rw [complexConjugate_action' ρ, star_star, hJ]

private theorem character_eq_trace (ρ : MatrixRep ℂ G d) (g : G) :
    ρ.toRepresentation.character g = Matrix.trace (ρ g) := by
  change LinearMap.trace ℂ (Fin d → ℂ) (ρ.toRepresentation g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d))]
  exact congrArg Matrix.trace
    (congrFun (congrArg DFunLike.coe (MatrixRep.ofRepresentation_toRepresentation ρ)) g)

/-- The character of the conjugate representation is the complex conjugate character. -/
theorem characterClass_complexConjugate (ρ : MatrixRep ℂ G d) (c : ConjClasses G) :
    characterClass ρ.complexConjugate.toRepresentation c =
      star (characterClass ρ.toRepresentation c) := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  simp only [characterClass_mk, character_eq_trace, Matrix.trace, Matrix.diag_apply,
    complexConjugate_apply, star_sum]

/-- The complex conjugate of an irreducible representation is irreducible. -/
theorem isIrreducible_complexConjugate [Fintype G] (ρ : MatrixRep ℂ G d)
    [Representation.IsIrreducible ρ.toRepresentation] :
    Representation.IsIrreducible ρ.complexConjugate.toRepresentation := by
  apply (isIrreducible_iff_classInnerProduct_eq_one _).mpr
  have h := (isIrreducible_iff_classInnerProduct_eq_one ρ.toRepresentation).mp inferInstance
  have he : classInnerProduct (characterClass ρ.complexConjugate.toRepresentation)
      (characterClass ρ.complexConjugate.toRepresentation) =
    classInnerProduct (characterClass ρ.toRepresentation) (characterClass ρ.toRepresentation) := by
    simp only [classInnerProduct, characterClass_complexConjugate, star_star]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  exact he.trans h

end MatrixRep

section ConjugatePairing

open GroupTheory

variable {G : Type*} [Group G] [Fintype G] {l : ℕ}
variable {d : Fin l → ℕ} {ρ : (i : Fin l) → MatrixRep ℂ G (d i)}
variable (h : IsCompleteMatrixFamily d ρ)

omit [Fintype G] in
include h in
private theorem eq_of_matrixRep_equiv {i j : Fin l}
    (e : (ρ i).toRepresentation.Equiv (ρ j).toRepresentation) : i = j :=
  Classical.byContradiction fun hne => (h.inequivalent hne).false (equivAsModule e)

include h in
private theorem exists_conjugatePartner (i : Fin l) :
    ∃ j, Nonempty ((ρ i).complexConjugate.toRepresentation.Equiv (ρ j).toRepresentation) := by
  let _ : Representation.IsIrreducible (ρ i).toRepresentation :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr (h.irreducible i)
  let _ := MatrixRep.isIrreducible_complexConjugate (ρ i)
  obtain ⟨j, ⟨e⟩⟩ := h.exists_linearEquiv (ρ i).complexConjugate.toRepresentation.asModule
  let f := (Representation.IntertwiningMap.equivLinearMapAsModule
    (ρ i).complexConjugate.toRepresentation (ρ j).toRepresentation).symm e.toLinearMap
  exact ⟨j, ⟨f.ofBijective (by exact e.bijective)⟩⟩

/-- Conjugation pairs the members of a complete family of complex irreducibles. -/
noncomputable def conjugatePartner (i : Fin l) : Fin l :=
  (exists_conjugatePartner h i).choose

/-- The chosen partner is equivalent to the conjugate representation. -/
noncomputable def conjugatePartnerEquiv (i : Fin l) :
    (ρ i).complexConjugate.toRepresentation.Equiv (ρ (conjugatePartner h i)).toRepresentation :=
  (exists_conjugatePartner h i).choose_spec.some

/-- Conjugating a complete family twice returns the original index. -/
theorem conjugatePartner_involutive : Function.Involutive (conjugatePartner h) := by
  intro i
  let e := MatrixRep.equivComplexConjugates (conjugatePartnerEquiv h i)
  let f := e.trans (conjugatePartnerEquiv h (conjugatePartner h i))
  have φ : (ρ i).toRepresentation.Equiv
      (ρ (conjugatePartner h (conjugatePartner h i))).toRepresentation := by
    simpa only [MatrixRep.complexConjugate_complexConjugate] using f
  exact (eq_of_matrixRep_equiv h φ).symm

/-- Conjugate partners have the same degree. -/
theorem conjugatePartner_degree (i : Fin l) : d (conjugatePartner h i) = d i := by
  have he := (conjugatePartnerEquiv h i).toLinearEquiv.finrank_eq
  simpa using he.symm

/-- A member of the family is its own conjugate partner exactly when its indicator is nonzero. -/
theorem conjugatePartner_eq_self_iff (i : Fin l) :
    conjugatePartner h i = i ↔
      frobeniusSchurIndicator (characterClass (ρ i).toRepresentation) ≠ 0 := by
  let _ : Representation.IsIrreducible (ρ i).toRepresentation :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr (h.irreducible i)
  rw [frobeniusSchurIndicator_ne_zero_iff_conjLinearEquiv, ← MatrixRep.complexConjugate_equiv_iff]
  constructor
  · intro hi
    let e := conjugatePartnerEquiv h i
    change (ρ i).complexConjugate.toRepresentation.Equiv (ρ (conjugatePartner h i)).toRepresentation at e
    let P (j : Fin l) := (ρ i).complexConjugate.toRepresentation.Equiv (ρ j).toRepresentation
    exact ⟨cast (congrArg P hi) e⟩
  · rintro ⟨e⟩
    exact eq_of_matrixRep_equiv h ((conjugatePartnerEquiv h i).symm.trans e)

end ConjugatePairing

section GroupAlgebraScalars

variable {G : Type*} [Monoid G]

/-- Extension of real group-algebra coefficients to the complex group algebra. -/
noncomputable def complexGroupAlgebraOfReal : MonoidAlgebra ℝ G →ₐ[ℝ] MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapAlgHom G (Algebra.ofId ℝ ℂ)

/-- Extending real group-algebra coefficients to the complex numbers is injective. -/
theorem complexGroupAlgebraOfReal_injective :
    Function.Injective (complexGroupAlgebraOfReal (G := G)) := by
  intro a b hab
  ext g
  apply Complex.ofReal_injective
  have he := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g) hab
  rw [complexGroupAlgebraOfReal, MonoidAlgebra.coeff_mapAlgHom,
    MonoidAlgebra.coeff_mapAlgHom] at he
  exact he

@[simp] theorem complexGroupAlgebraOfReal_single (g : G) (a : ℝ) :
    complexGroupAlgebraOfReal (MonoidAlgebra.single g a) = MonoidAlgebra.single g (a : ℂ) :=
  MonoidAlgebra.mapAlgHom_single _ _ _

end GroupAlgebraScalars

section QuaternionicFactor

open Module
open scoped Quaternion

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (J : V ≃ₛₗ[starRingEnd ℂ] V) (hJ : ∀ x, J (J x) = -x)

@[instance_reducible]
private noncomputable def quaternionicModule : Module ℍ[ℝ] (RestrictScalars ℝ ℂ V) :=
  Module.compHom (RestrictScalars ℝ ℂ V) (quaternionicScalarAction J hJ).toRingHom

omit [FiniteDimensional ℂ V] in
private theorem quaternionicScalarTower :
    letI := quaternionicModule J hJ
    IsScalarTower ℝ ℍ[ℝ] (RestrictScalars ℝ ℂ V) := by
  let _ := quaternionicModule J hJ
  constructor
  intro r q x
  change quaternionicScalarAction J hJ (r • q) x = r • quaternionicScalarAction J hJ q x
  rw [map_smul, LinearMap.smul_apply]

private theorem finite_restrictReal : Module.Finite ℝ (RestrictScalars ℝ ℂ V) := by
  let W := RestrictScalars ℝ ℂ V
  let _ : Module ℂ W := RestrictScalars.moduleOrig ℝ ℂ V
  let _ : IsScalarTower ℝ ℂ W := RestrictScalars.isScalarTower ℝ ℂ V
  let _ : Module.Finite ℂ W := ‹Module.Finite ℂ V›
  exact Module.Finite.trans (R := ℝ) ℂ W

private theorem finrank_restrictReal :
    Module.finrank ℝ (RestrictScalars ℝ ℂ V) = 2 * Module.finrank ℂ V := by
  let W := RestrictScalars ℝ ℂ V
  let _ : Module ℂ W := RestrictScalars.moduleOrig ℝ ℂ V
  let _ : IsScalarTower ℝ ℂ W := RestrictScalars.isScalarTower ℝ ℂ V
  let _ : Module.Finite ℂ W := ‹Module.Finite ℂ V›
  let _ : Module.Free ℂ W :=
    @Module.Free.of_divisionRing ℂ W inferInstance inferInstance (RestrictScalars.moduleOrig ℝ ℂ V)
  have he := Module.finrank_mul_finrank ℝ ℂ W
  rw [Complex.finrank_real_complex] at he
  exact he.symm

private theorem finrank_quaternionicModule :
    letI := quaternionicModule J hJ
    2 * Module.finrank ℍ[ℝ] (RestrictScalars ℝ ℂ V) = Module.finrank ℂ V := by
  let W := RestrictScalars ℝ ℂ V
  let _ : Module ℍ[ℝ] W := quaternionicModule J hJ
  let _ : IsScalarTower ℝ ℍ[ℝ] W := quaternionicScalarTower J hJ
  let _ : Module.Finite ℝ W := finite_restrictReal
  let _ : Module.Free ℍ[ℝ] W :=
    @Module.Free.of_divisionRing ℍ[ℝ] W inferInstance inferInstance (quaternionicModule J hJ)
  let _ : Module.Finite ℍ[ℝ] W := Module.Finite.of_restrictScalars_finite ℝ ℍ[ℝ] W
  have he := Module.finrank_mul_finrank ℝ ℍ[ℝ] W
  rw [Quaternion.finrank_eq_four, finrank_restrictReal] at he
  change 2 * Module.finrank ℍ[ℝ] W = Module.finrank ℂ V
  omega

variable {G : Type*} [Group G]

/-- A quaternionic structure equips the real scalar restriction with a quaternionic group action. -/
private noncomputable def quaternionicRepresentation (ρ : Representation ℂ G V)
    (hcomm : ∀ g x, J (ρ g x) = ρ g (J x)) :
    letI := quaternionicModule J hJ
    Representation ℍ[ℝ] G (RestrictScalars ℝ ℂ V) := by
  let W := RestrictScalars ℝ ℂ V
  letI : Module ℍ[ℝ] W := quaternionicModule J hJ
  let e := RestrictScalars.addEquiv ℝ ℂ V
  let f (g : G) : W →ₗ[ℍ[ℝ]] W :=
    { toFun := fun x => e.symm (ρ g (e x))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun q x => by
        apply e.injective
        change e (e.symm (ρ g (e (quaternionicScalarAction J hJ q x)))) =
          e (quaternionicScalarAction J hJ q (e.symm (ρ g (e x))))
        rw [e.apply_symm_apply, ← e.symm_apply_apply x]
        exact quaternionicScalarAction_intertwines ρ J hJ hcomm g q (e x) }
  exact { toFun := f
          map_one' := LinearMap.ext fun x => by
            change e.symm (ρ 1 (e x)) = x
            rw [map_one, Module.End.one_apply, e.symm_apply_apply]
          map_mul' := fun g h => LinearMap.ext fun x => by
            change e.symm (ρ (g * h) (e x)) = e.symm (ρ g (e (e.symm (ρ h (e x)))))
            rw [map_mul, Module.End.mul_apply, e.apply_symm_apply] }

omit [FiniteDimensional ℂ V] in
private theorem quaternionicRepresentation_apply (ρ : Representation ℂ G V)
    (hcomm : ∀ g x, J (ρ g x) = ρ g (J x)) (g : G) (x : RestrictScalars ℝ ℂ V) :
    let e := RestrictScalars.addEquiv ℝ ℂ V
    e (quaternionicRepresentation J hJ ρ hcomm g x) = ρ g (e x) :=
  (RestrictScalars.addEquiv ℝ ℂ V).apply_symm_apply _

include hJ in
/-- A quaternionic representation has even complex degree and its real group-algebra action
is given by matrices of half that degree over the quaternions. -/
theorem exists_quaternionicMatrixAction (ρ : Representation ℂ G V)
    (hcomm : ∀ g x, J (ρ g x) = ρ g (J x)) :
    let n := Module.finrank ℂ V / 2
    Even (Module.finrank ℂ V) ∧
      ∃ F : MonoidAlgebra ℝ G →ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ],
        ∀ a, F a = 0 ↔ ρ.asAlgebraHom (complexGroupAlgebraOfReal a) = 0 := by
  let W := RestrictScalars ℝ ℂ V
  let _ : Module ℍ[ℝ] W := quaternionicModule J hJ
  let _ : IsScalarTower ℝ ℍ[ℝ] W := quaternionicScalarTower J hJ
  let _ : Module.Finite ℝ W := finite_restrictReal
  let _ : Module.Free ℍ[ℝ] W :=
    @Module.Free.of_divisionRing ℍ[ℝ] W inferInstance inferInstance (quaternionicModule J hJ)
  let _ : Module.Finite ℍ[ℝ] W := Module.Finite.of_restrictScalars_finite ℝ ℍ[ℝ] W
  let _ : SMulCommClass ℍ[ℝ] ℝ W := ⟨fun q r x => by
    rw [← algebraMap_smul ℍ[ℝ] r x, ← algebraMap_smul ℍ[ℝ] r (q • x),
      smul_smul, smul_smul, Algebra.commutes]⟩
  let n := Module.finrank ℂ V / 2
  have hdim : 2 * Module.finrank ℍ[ℝ] W = Module.finrank ℂ V := finrank_quaternionicModule J hJ
  have hn : Module.finrank ℍ[ℝ] W = n := by dsimp only [n]; omega
  have heven : Even (Module.finrank ℂ V) :=
    ⟨Module.finrank ℍ[ℝ] W, by omega⟩
  let b := (Module.finBasis ℍ[ℝ] W).reindex (finCongr hn)
  let e := RestrictScalars.addEquiv ℝ ℂ V
  let R := quaternionicRepresentation J hJ ρ hcomm
  let L : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℍ[ℝ] W := MonoidAlgebra.lift ℝ _ G R
  let E : Module.End ℍ[ℝ] W ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ] :=
    (b.equivFun.conjAlgEquiv ℝ).trans
      ((endVecAlgEquivMatrixEnd (Fin n) ℝ ℍ[ℝ] ℍ[ℝ]).trans
        (((AlgEquiv.moduleEndSelf ℝ).symm.trans Quaternion.starAe.symm).mapMatrix))
  refine ⟨heven, E.toAlgHom.comp L, fun a => ?_⟩
  have hcompat (x : W) :
      e (L a x) = ρ.asAlgebraHom (complexGroupAlgebraOfReal a) (e x) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [map_zero, LinearMap.zero_apply]
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb]
    | single g r =>
      simp only [L, MonoidAlgebra.lift_single, complexGroupAlgebraOfReal_single,
        Representation.asAlgebraHom_single, LinearMap.smul_apply]
      exact (RestrictScalars.addEquiv_map_smul ℝ ℂ V r (R g x)).trans
        (congrArg (fun z : V => (r : ℂ) • z) (quaternionicRepresentation_apply J hJ ρ hcomm g x))
  change E (L a) = 0 ↔ _
  rw [map_eq_zero_iff _ E.injective]
  constructor
  · intro hz
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← hcompat, hz, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  · intro hz
    apply LinearMap.ext
    intro x
    apply e.injective
    rw [hcompat, hz, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end QuaternionicFactor

section RealAndComplexFactors

open Module GroupTheory

variable {G : Type*} [Group G]

private theorem groupAlgebra_algHom_ext {k G A : Type*} [CommSemiring k] [Monoid G]
    [Semiring A] [Algebra k A] {f g : MonoidAlgebra k G →ₐ[k] A}
    (h : ∀ x, f (MonoidAlgebra.single x 1) = g (MonoidAlgebra.single x 1)) : f = g :=
  (MonoidAlgebra.lift k A G).symm.injective (MonoidHom.ext h)

private noncomputable def complexBlockOfReal {d : ℕ} (ρ : MatrixRep ℂ G d) :
    MonoidAlgebra ℝ G →ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  MonoidAlgebra.lift ℝ _ G ρ

private theorem complexBlockOfReal_eq_complexLift {d : ℕ} (ρ : MatrixRep ℂ G d)
    (a : MonoidAlgebra ℝ G) :
    complexBlockOfReal ρ a = MonoidAlgebra.lift ℂ _ G ρ (complexGroupAlgebraOfReal a) := by
  let L := MonoidAlgebra.lift ℂ _ G ρ
  have h : complexBlockOfReal ρ = (L.restrictScalars ℝ).comp complexGroupAlgebraOfReal := by
    apply groupAlgebra_algHom_ext
    intro g
    simp only [complexBlockOfReal, MonoidAlgebra.lift_single, one_smul, AlgHom.comp_apply,
      complexGroupAlgebraOfReal_single, AlgHom.restrictScalars_apply, Complex.ofReal_one, L]
  exact DFunLike.congr_fun h a

private theorem complexBlockOfReal_ofRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d : ℕ} (b : Basis (Fin d) ℂ V) (ρ : Representation ℂ G V) (a : MonoidAlgebra ℝ G) :
    complexBlockOfReal (MatrixRep.ofRepresentation b ρ) a =
      LinearMap.toMatrix b b (ρ.asAlgebraHom (complexGroupAlgebraOfReal a)) := by
  rw [complexBlockOfReal_eq_complexLift]
  have he : (MonoidAlgebra.lift ℂ _ G (MatrixRep.ofRepresentation b ρ)) =
      (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ.asAlgebraHom := by
    apply groupAlgebra_algHom_ext
    intro g
    rw [MonoidAlgebra.lift_single, one_smul, AlgHom.comp_apply,
      Representation.asAlgebraHom_single_one]
    rfl
  exact DFunLike.congr_fun he (complexGroupAlgebraOfReal a)

private theorem complexBlockOfReal_eq_zero {d : ℕ} (ρ : MatrixRep ℂ G d) (a : MonoidAlgebra ℝ G) :
    complexBlockOfReal ρ a = 0 ↔
      ρ.toRepresentation.asAlgebraHom (complexGroupAlgebraOfReal a) = 0 := by
  nth_rw 1 [← MatrixRep.ofRepresentation_toRepresentation ρ]
  rw [complexBlockOfReal_ofRepresentation]
  exact map_eq_zero_iff _ (LinearMap.toMatrix (Pi.basisFun ℂ (Fin d))
    (Pi.basisFun ℂ (Fin d))).injective

private theorem complexBlockOfReal_eq_fourier {l : ℕ} (d : Fin l → ℕ)
    (ρ : (i : Fin l) → MatrixRep ℂ G (d i)) (a : MonoidAlgebra ℝ G) (i : Fin l) :
    complexBlockOfReal (ρ i) a = fourierAlgHom d ρ (complexGroupAlgebraOfReal a) i := by
  rw [complexBlockOfReal_eq_complexLift]
  have h : (MonoidAlgebra.lift ℂ _ G (ρ i)) =
      (Pi.evalAlgHom ℂ _ i).comp (fourierAlgHom d ρ) := by
    apply groupAlgebra_algHom_ext
    intro g
    simp only [fourierAlgHom, MonoidAlgebra.lift_single, one_smul, AlgHom.comp_apply,
      Pi.evalAlgHom_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  exact DFunLike.congr_fun h (complexGroupAlgebraOfReal a)

private theorem complexBlockOfReal_conjugate {d : ℕ} (ρ : MatrixRep ℂ G d) (a : MonoidAlgebra ℝ G) :
    complexBlockOfReal ρ.complexConjugate a =
      Complex.conjAe.toAlgHom.mapMatrix (complexBlockOfReal ρ a) := by
  have h : complexBlockOfReal ρ.complexConjugate =
      Complex.conjAe.toAlgHom.mapMatrix.comp (complexBlockOfReal ρ) := by
    apply groupAlgebra_algHom_ext
    intro g
    rw [complexBlockOfReal, complexBlockOfReal, AlgHom.comp_apply, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single, one_smul, one_smul]
    rfl
  exact DFunLike.congr_fun h a

private theorem algebraAction_eq_zero_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (φ : ρ.Equiv σ) (a : MonoidAlgebra ℂ G) (ha : ρ.asAlgebraHom a = 0) :
    σ.asAlgebraHom a = 0 := by
  have hcomp (u : MonoidAlgebra ℂ G) (x : V) :
      φ (ρ.asAlgebraHom u x) = σ.asAlgebraHom u (φ x) := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp [map_add, LinearMap.add_apply, ha, hb]
    | single g r =>
      simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul]
      exact congrArg (fun x : W => r • x) (LinearMap.congr_fun (φ.isIntertwining' g) x)
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := φ.toLinearEquiv.surjective y
  change σ.asAlgebraHom a (φ x) = 0
  rw [← hcomp, ha, LinearMap.zero_apply, map_zero]

private theorem complexBlockOfReal_eq_zero_conjugatePartner {l : ℕ}
    {d : Fin l → ℕ} {ρ : (i : Fin l) → MatrixRep ℂ G (d i)}
    [Fintype G] (h : IsCompleteMatrixFamily d ρ) (i : Fin l) (a : MonoidAlgebra ℝ G)
    (ha : complexBlockOfReal (ρ i) a = 0) :
    complexBlockOfReal (ρ (conjugatePartner h i)) a = 0 := by
  apply (complexBlockOfReal_eq_zero _ a).mpr
  apply algebraAction_eq_zero_of_equiv (conjugatePartnerEquiv h i)
  apply (complexBlockOfReal_eq_zero _ a).mp
  rw [complexBlockOfReal_conjugate, ha, map_zero]

/-- The real group-algebra action on a representation with a real structure has a real matrix
model of the same degree. -/
theorem exists_realMatrixAction {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (J : V ≃ₛₗ[starRingEnd ℂ] V)
    (hJ : Function.Involutive J) (hcomm : ∀ g x, J (ρ g x) = ρ g (J x)) :
    let n := Module.finrank ℂ V
    ∃ F : MonoidAlgebra ℝ G →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      ∀ a, F a = 0 ↔ ρ.asAlgebraHom (complexGroupAlgebraOfReal a) = 0 := by
  obtain ⟨b, σ, hσ⟩ := exists_realMatrixForm ρ J hJ hcomm
  let F := MonoidAlgebra.lift ℝ _ G σ
  let c := (Algebra.ofId ℝ ℂ).mapMatrix (m := Fin (Module.finrank ℂ V))
  have hc : c.comp F = complexBlockOfReal (MatrixRep.ofRepresentation b ρ) := by
    apply groupAlgebra_algHom_ext
    intro g
    simp only [AlgHom.comp_apply, F, complexBlockOfReal, MonoidAlgebra.lift_single, one_smul]
    exact hσ g
  refine ⟨F, fun a => ?_⟩
  have h := DFunLike.congr_fun hc a
  change c (F a) = _ at h
  rw [complexBlockOfReal_ofRepresentation] at h
  have hinj : Function.Injective c := Matrix.map_injective Complex.ofReal_injective
  rw [← map_eq_zero_iff c hinj, h, map_eq_zero_iff _ (LinearMap.toMatrix b b).injective]

end RealAndComplexFactors

section RealWedderburn

open Module GroupTheory
open scoped Quaternion

variable {G : Type*} [Group G] [Fintype G] {l : ℕ}
variable {d : Fin l → ℕ} {ρ : (i : Fin l) → MatrixRep ℂ G (d i)}
variable (h : IsCompleteMatrixFamily d ρ)

private noncomputable abbrev indicatorAt (ρ : (i : Fin l) → MatrixRep ℂ G (d i)) (i : Fin l) : ℂ :=
  frobeniusSchurIndicator (characterClass (ρ i).toRepresentation)

private noncomputable abbrev realTypeIndices (ρ : (i : Fin l) → MatrixRep ℂ G (d i)) :=
  {i : Fin l // indicatorAt ρ i = 1}

private noncomputable abbrev quaternionicTypeIndices (ρ : (i : Fin l) → MatrixRep ℂ G (d i)) :=
  {i : Fin l // indicatorAt ρ i = -1}

private noncomputable abbrev complexTypeIndices := {i : Fin l // i < conjugatePartner h i}

/-- Real group-algebra factors indexed by real type, least conjugate-pair representative, and
quaternionic type. -/
noncomputable abbrev RealWedderburnFactors :=
  ((i : realTypeIndices ρ) → Matrix (Fin (d i.1)) (Fin (d i.1)) ℝ) ×
  ((i : complexTypeIndices h) → Matrix (Fin (d i.1)) (Fin (d i.1)) ℂ) ×
  ((i : quaternionicTypeIndices ρ) → Matrix (Fin (d i.1 / 2)) (Fin (d i.1 / 2)) ℍ[ℝ])

private theorem indicator_eq_zero_of_partner_ne {i : Fin l} (hne : conjugatePartner h i ≠ i) :
    indicatorAt ρ i = 0 := by
  by_contra hz
  exact hne ((conjugatePartner_eq_self_iff h i).mpr hz)

include h in
private theorem indicator_eq_zero_of_ne_signs {i : Fin l}
    (hp : indicatorAt ρ i ≠ 1) (hn : indicatorAt ρ i ≠ -1) : indicatorAt ρ i = 0 := by
  let _ : Representation.IsIrreducible (ρ i).toRepresentation :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr (h.irreducible i)
  exact (frobeniusSchurIndicator_trichotomy (ρ i).toRepresentation).resolve_right
    (not_or.mpr ⟨hp, hn⟩)

private noncomputable def ungroupRealWedderburnIndices :
    realTypeIndices ρ ⊕ ((complexTypeIndices h × Bool) ⊕ quaternionicTypeIndices ρ) → Fin l
  | .inl i => i.1
  | .inr (.inl (i, false)) => i.1
  | .inr (.inl (i, true)) => conjugatePartner h i.1
  | .inr (.inr i) => i.1

private theorem partner_lt_of_indicator_eq_zero {i : Fin l} (hi : indicatorAt ρ i = 0)
    (hlt : ¬i < conjugatePartner h i) : conjugatePartner h i < i := by
  have hne : conjugatePartner h i ≠ i := fun he =>
    ((conjugatePartner_eq_self_iff h i).mp he) hi
  exact lt_of_le_of_ne (le_of_not_gt hlt) hne

private noncomputable def groupRealWedderburnIndices (i : Fin l) :
    realTypeIndices ρ ⊕ ((complexTypeIndices h × Bool) ⊕ quaternionicTypeIndices ρ) := by
  classical
  exact if hp : indicatorAt ρ i = 1 then .inl ⟨i, hp⟩
    else if hn : indicatorAt ρ i = -1 then .inr (.inr ⟨i, hn⟩)
    else if hlt : i < conjugatePartner h i then .inr (.inl (⟨i, hlt⟩, false))
    else .inr (.inl (⟨conjugatePartner h i, by
      rw [conjugatePartner_involutive h i]
      exact partner_lt_of_indicator_eq_zero h (indicator_eq_zero_of_ne_signs h hp hn) hlt⟩, true))

private noncomputable def realWedderburnIndicesEquiv :
    (realTypeIndices ρ ⊕ ((complexTypeIndices h × Bool) ⊕ quaternionicTypeIndices ρ)) ≃ Fin l where
  toFun := ungroupRealWedderburnIndices h
  invFun := groupRealWedderburnIndices h
  left_inv := by
    intro i
    rcases i with i | ((⟨i, b⟩) | i)
    · have hi : indicatorAt ρ i.1 = 1 := i.2
      simp [ungroupRealWedderburnIndices, groupRealWedderburnIndices, hi]
    · cases b
      · have hi := indicator_eq_zero_of_partner_ne h (ne_of_gt i.2)
        simp [ungroupRealWedderburnIndices, groupRealWedderburnIndices, hi, i.2]
      · have hlt : conjugatePartner h (conjugatePartner h i.1) < conjugatePartner h i.1 := by
          rw [conjugatePartner_involutive h i.1]
          exact i.2
        have hi := indicator_eq_zero_of_partner_ne h (ne_of_lt hlt)
        have hle : i.1 ≤ conjugatePartner h i.1 := le_of_lt i.2
        simp [ungroupRealWedderburnIndices, groupRealWedderburnIndices, hi, hle,
          conjugatePartner_involutive h i.1]
    · have hi : indicatorAt ρ i.1 = -1 := i.2
      norm_num [ungroupRealWedderburnIndices, groupRealWedderburnIndices, hi]
  right_inv := by
    intro i
    classical
    by_cases hp : indicatorAt ρ i = 1
    · simp only [groupRealWedderburnIndices, dite_eq_left hp, ungroupRealWedderburnIndices]
    by_cases hn : indicatorAt ρ i = -1
    · simp only [groupRealWedderburnIndices, dite_eq_right hp, dite_eq_left hn, ungroupRealWedderburnIndices]
    by_cases he : i < conjugatePartner h i
    · simp only [groupRealWedderburnIndices, dite_eq_right hp, dite_eq_right hn, dite_eq_left he,
        ungroupRealWedderburnIndices]
    · simp only [groupRealWedderburnIndices, dite_eq_right hp, dite_eq_right hn, dite_eq_right he,
        ungroupRealWedderburnIndices, conjugatePartner_involutive h i]

private theorem finrank_realWedderburnFactors
    (hEven : ∀ i : quaternionicTypeIndices ρ, Even (d i.1)) :
    Module.finrank ℝ (RealWedderburnFactors h) = ∑ i, d i ^ 2 := by
  classical
  have hp := Equiv.sum_comp (realWedderburnIndicesEquiv h) (fun i => d i ^ 2)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool] at hp
  rw [← hp]
  simp only [RealWedderburnFactors, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_matrix, Fintype.card_fin, CommSemiring.finrank_self, mul_one,
    Complex.finrank_real_complex, Quaternion.finrank_eq_four]
  have hq (i : quaternionicTypeIndices ρ) :
      d i.1 / 2 * (d i.1 / 2) * 4 = d i.1 ^ 2 := by
    obtain ⟨k, hk⟩ := hEven i
    have hd : d i.1 / 2 = k := by omega
    rw [hd, hk]
    ring
  simp only [realWedderburnIndicesEquiv, Equiv.coe_fn_mk, ungroupRealWedderburnIndices,
    conjugatePartner_degree, hq, pow_two]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Over the real numbers the group algebra has a real block for every indicator-one character,
a complex block for each conjugate pair of indicator-zero characters, and a quaternionic block
of half the complex degree for every indicator-minus-one character. -/
noncomputable def realWedderburnAlgEquiv :
    MonoidAlgebra ℝ G ≃ₐ[ℝ] RealWedderburnFactors h := by
  classical
  let _ (i : Fin l) : Representation.IsIrreducible (ρ i).toRepresentation :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr (h.irreducible i)
  have hdeg (i : Fin l) : Module.finrank ℂ (Fin (d i) → ℂ) = d i := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hR (i : realTypeIndices ρ) :
      ∃ F : MonoidAlgebra ℝ G →ₐ[ℝ] Matrix (Fin (d i.1)) (Fin (d i.1)) ℝ,
        ∀ a, F a = 0 ↔ complexBlockOfReal (ρ i.1) a = 0 := by
    obtain ⟨J, hcomm, hJ⟩ :=
      (frobeniusSchurIndicator_eq_one_iff_realStructure (ρ i.1).toRepresentation).mp i.2
    let P (n : ℕ) : Prop :=
      ∃ F : MonoidAlgebra ℝ G →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ,
        ∀ a, F a = 0 ↔ (ρ i.1).toRepresentation.asAlgebraHom (complexGroupAlgebraOfReal a) = 0
    have hForm : P (Module.finrank ℂ (Fin (d i.1) → ℂ)) :=
      exists_realMatrixAction (ρ i.1).toRepresentation J hJ hcomm
    obtain ⟨F, hF⟩ : P (d i.1) := hdeg i.1 ▸ hForm
    exact ⟨F, fun a => (hF a).trans (complexBlockOfReal_eq_zero _ a).symm⟩
  have hH (i : quaternionicTypeIndices ρ) :
      Even (d i.1) ∧
        ∃ F : MonoidAlgebra ℝ G →ₐ[ℝ] Matrix (Fin (d i.1 / 2)) (Fin (d i.1 / 2)) ℍ[ℝ],
          ∀ a, F a = 0 ↔ complexBlockOfReal (ρ i.1) a = 0 := by
    obtain ⟨J, hcomm, hJ⟩ :=
      (frobeniusSchurIndicator_eq_neg_one_iff_quaternionicStructure (ρ i.1).toRepresentation).mp i.2
    let P (n : ℕ) : Prop :=
      Even n ∧ ∃ F : MonoidAlgebra ℝ G →ₐ[ℝ] Matrix (Fin (n / 2)) (Fin (n / 2)) ℍ[ℝ],
        ∀ a, F a = 0 ↔ (ρ i.1).toRepresentation.asAlgebraHom (complexGroupAlgebraOfReal a) = 0
    have hForm : P (Module.finrank ℂ (Fin (d i.1) → ℂ)) :=
      exists_quaternionicMatrixAction J hJ (ρ i.1).toRepresentation hcomm
    obtain ⟨he, F, hF⟩ : P (d i.1) := hdeg i.1 ▸ hForm
    exact ⟨he, F, fun a => (hF a).trans (complexBlockOfReal_eq_zero _ a).symm⟩
  let FR (i : realTypeIndices ρ) := (hR i).choose
  let FH (i : quaternionicTypeIndices ρ) := (hH i).2.choose
  let F : MonoidAlgebra ℝ G →ₐ[ℝ] RealWedderburnFactors h :=
    (AlgHom.pi FR).prod
      ((AlgHom.pi fun i : complexTypeIndices h => complexBlockOfReal (ρ i.1)).prod (AlgHom.pi FH))
  have hkernel (a : MonoidAlgebra ℝ G) (ha : F a = 0) : a = 0 := by
    have hall (i : Fin l) : complexBlockOfReal (ρ i) a = 0 := by
      by_cases hp : indicatorAt ρ i = 1
      · let j : realTypeIndices ρ := ⟨i, hp⟩
        have hj : FR j a = 0 := congrArg (fun v : RealWedderburnFactors h => v.1 j) ha
        exact ((hR j).choose_spec a).mp hj
      by_cases hn : indicatorAt ρ i = -1
      · let j : quaternionicTypeIndices ρ := ⟨i, hn⟩
        have hj : FH j a = 0 := congrArg (fun v : RealWedderburnFactors h => v.2.2 j) ha
        exact (((hH j).2.choose_spec a).mp hj)
      by_cases hlt : i < conjugatePartner h i
      · let j : complexTypeIndices h := ⟨i, hlt⟩
        exact congrArg (fun v : RealWedderburnFactors h => v.2.1 j) ha
      · have hpartner := partner_lt_of_indicator_eq_zero h
          (indicator_eq_zero_of_ne_signs h hp hn) hlt
        let j : complexTypeIndices h := ⟨conjugatePartner h i, by
          rw [conjugatePartner_involutive h i]
          exact hpartner⟩
        have hzero : complexBlockOfReal (ρ (conjugatePartner h i)) a = 0 :=
          congrArg (fun v : RealWedderburnFactors h => v.2.1 j) ha
        have hz := complexBlockOfReal_eq_zero_conjugatePartner h _ _ hzero
        rw [conjugatePartner_involutive h i] at hz
        exact hz
    apply complexGroupAlgebraOfReal_injective (G := G)
    rw [map_zero]
    apply (fourierAlgEquiv d ρ h).injective
    rw [map_zero]
    change fourierAlgHom d ρ (complexGroupAlgebraOfReal a) = 0
    exact funext fun i => (complexBlockOfReal_eq_fourier d ρ a i).symm.trans (hall i)
  have hFi : Function.Injective F := (LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr hkernel) : Function.Injective F.toLinearMap)
  have hdim : Module.finrank ℝ (MonoidAlgebra ℝ G) = Module.finrank ℝ (RealWedderburnFactors h) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℝ),
      finrank_realWedderburnFactors h (fun i => (hH i).1)]
    exact sum_degree_sq d ρ h
  have hFs : Function.Surjective F.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) hdim).mp hFi
  exact AlgEquiv.ofBijective F ⟨hFi, hFs⟩

end RealWedderburn

end OpenTanuki.RepresentationTheory
