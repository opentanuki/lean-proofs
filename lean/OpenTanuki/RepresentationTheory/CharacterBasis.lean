import OpenTanuki.RepresentationTheory.Characters
import OpenTanuki.RepresentationTheory.CompleteFamily
import Mathlib.Tactic.Group

/-! A complete irreducible family gives a basis of complex class functions.
The Fourier equivalence detects the central element associated to a class function. -/

namespace OpenTanuki.RepresentationTheory

open GroupTheory Module
open scoped Matrix

variable {G : Type*} [Group G] [Fintype G] {l : ℕ} (d : Fin l → ℕ)
  (ρ : (i : Fin l) → MatrixRep ℂ G (d i))

private noncomputable def classElement (χ : ConjClasses G → ℂ) : MonoidAlgebra ℂ G :=
  ∑ g : G, MonoidAlgebra.single g (χ (ConjClasses.mk g⁻¹))

private theorem classElement_commute (χ : ConjClasses G → ℂ) (g : G) :
    classElement χ * MonoidAlgebra.single g 1 = MonoidAlgebra.single g 1 * classElement χ := by
  classical
  simp only [classElement, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
    one_mul, mul_one]
  let c := (MulAut.conj g⁻¹).toEquiv
  conv_rhs => rw [← Equiv.sum_comp c]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : ConjClasses.mk (c a)⁻¹ = ConjClasses.mk a⁻¹ := by
    symm
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    refine isConj_iff.mpr ⟨g⁻¹, ?_⟩
    change g⁻¹ * a⁻¹ * (g⁻¹)⁻¹ = (g⁻¹ * a * (g⁻¹)⁻¹)⁻¹
    group
  have hgc : g * c a = a * g := by
    change g * (g⁻¹ * a * (g⁻¹)⁻¹) = _
    group
  rw [hc, hgc]

private theorem classElement_coeff (χ : ConjClasses G → ℂ) (g : G) :
    (classElement χ).coeff g = χ (ConjClasses.mk g⁻¹) := by
  classical
  simp only [classElement, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Fintype.sum_ite_eq']

omit [Fintype G] in
private theorem trace_toRepresentation (p : MatrixRep ℂ G (d i)) (g : G) :
    p.toRepresentation.character g = Matrix.trace (p g) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (d i)))]
  change Matrix.trace (MatrixRep.ofRepresentation (Pi.basisFun ℂ (Fin (d i))) p.toRepresentation g) = _
  rw [MatrixRep.ofRepresentation_toRepresentation]

omit [Fintype G] in
private theorem fourierAlgHom_single (g : G) (z : ℂ) (i : Fin l) :
    fourierAlgHom d ρ (MonoidAlgebra.single g z) i = z • ρ i g := by
  simp [fourierAlgHom]

private theorem trace_fourier_classElement (χ : ConjClasses G → ℂ) (i : Fin l) :
    Matrix.trace (fourierAlgHom d ρ (classElement χ) i) =
      ∑ g : G, χ (ConjClasses.mk g) * (ρ i).toRepresentation.character g⁻¹ := by
  simp only [classElement, map_sum, Finset.sum_apply, fourierAlgHom_single, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, ← trace_toRepresentation d]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.inv G)]
  simp only [Equiv.inv_apply, inv_inv]

private theorem fourier_classElement_eq_zero (h : IsCompleteMatrixFamily d ρ)
    (χ : ConjClasses G → ℂ) (hz : ∀ i, classInnerProduct χ (characterClass (ρ i).toRepresentation) = 0)
    (i : Fin l) : fourierAlgHom d ρ (classElement χ) i = 0 := by
  let r := (ρ i).toRepresentation
  let _ : Representation.IsIrreducible r :=
    (Representation.irreducible_iff_isSimpleModule_asModule r).mpr (h.irreducible i)
  let M := fourierAlgHom d ρ (classElement χ) i
  let e := Matrix.toLinAlgEquiv' (n := Fin (d i)) (R := ℂ)
  have hM (g : G) : M * ρ i g = ρ i g * M := by
    let φ : MonoidAlgebra ℂ G →ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ :=
      (Pi.evalAlgHom ℂ _ i).comp (fourierAlgHom d ρ)
    have hh := congrArg φ (classElement_commute χ g)
    rw [map_mul, map_mul] at hh
    change M * fourierAlgHom d ρ (MonoidAlgebra.single g 1) i =
      fourierAlgHom d ρ (MonoidAlgebra.single g 1) i * M at hh
    simpa only [fourierAlgHom_single, one_smul] using hh
  let f : Representation.IntertwiningMap r r :=
    { toLinearMap := e M
      isIntertwining' := fun g => by
        change e M ∘ₗ e (ρ i g) = e (ρ i g) ∘ₗ e M
        simp only [← Module.End.mul_eq_comp, ← map_mul, hM] }
  obtain ⟨s, hs⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := r)).2 f
  have hscalar : M = s • 1 := by
    apply e.injective
    rw [map_smul, map_one]
    rw [Algebra.algebraMap_eq_smul_one] at hs
    exact (congrArg Representation.IntertwiningMap.toLinearMap hs).symm
  have ht : Matrix.trace M = 0 := by
    change Matrix.trace (fourierAlgHom d ρ (classElement χ) i) = 0
    rw [trace_fourier_classElement]
    have hh := hz i
    simp only [classInnerProduct, characterClass_mk, ← character_inv_eq_star] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (NeZero.ne (Nat.card G : ℂ)))
  by_cases hi : d i = 0
  · ext j
    exact (Fin.elim0 (hi ▸ j))
  · rw [hscalar, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
    have hs0 := (mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr hi)
    change M = 0
    rw [hscalar, hs0, zero_smul]

/-- The only class function orthogonal to every member of a complete irreducible family is zero. -/
theorem classFunction_eq_zero_of_orthogonal (h : IsCompleteMatrixFamily d ρ)
    (χ : ConjClasses G → ℂ)
    (hz : ∀ i, classInnerProduct χ (characterClass (ρ i).toRepresentation) = 0) : χ = 0 := by
  have ha : classElement χ = 0 := (fourierAlgEquiv d ρ h).injective (by
    rw [map_zero]
    exact funext fun i => fourier_classElement_eq_zero d ρ h χ hz i)
  funext c
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  have hh := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g⁻¹) ha
  simpa only [classElement_coeff, inv_inv, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Pi.zero_apply] using hh

/-- The degrees of the members of a complete irreducible family satisfy the dimension formula. -/
theorem sum_degree_sq (h : IsCompleteMatrixFamily d ρ) :
    Fintype.card G = ∑ i, d i ^ 2 := by
  have he := (fourierAlgEquiv d ρ h).toLinearEquiv.finrank_eq
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Module.finrank_pi_fintype] at he
  simpa only [Module.finrank_matrix, Fintype.card_fin, CommSemiring.finrank_self, pow_two,
    mul_one] using he

variable {d ρ}

private theorem characterFamily_orthogonal (h : IsCompleteMatrixFamily d ρ) (i j : Fin l) :
    classInnerProduct (characterClass (ρ i).toRepresentation)
      (characterClass (ρ j).toRepresentation) = if i = j then 1 else 0 := by
  classical
  let _ (i : Fin l) : Representation.IsIrreducible (ρ i).toRepresentation :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr (h.irreducible i)
  rw [classInnerProduct_irreducible]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left (show Nonempty _ from ⟨Representation.Equiv.refl _⟩), ite_eq_left rfl]
  · have hne : ¬ Nonempty ((ρ j).toRepresentation.Equiv (ρ i).toRepresentation) :=
      fun ⟨e⟩ => (h.inequivalent (Ne.symm he)).false (equivAsModule e)
    rw [ite_eq_right hne, ite_eq_right he]

private noncomputable def pairWithClass (ψ : ConjClasses G → ℂ) :
    (ConjClasses G → ℂ) →ₗ[ℂ] ℂ :=
  (Nat.card G : ℂ)⁻¹ • ∑ g : G, star (ψ (ConjClasses.mk g)) • LinearMap.proj (ConjClasses.mk g)

private theorem pairWithClass_apply (χ ψ : ConjClasses G → ℂ) :
    pairWithClass ψ χ = classInnerProduct χ ψ := by
  simp only [pairWithClass, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    smul_eq_mul, classInnerProduct]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private noncomputable def characterCoordinates (d : Fin l → ℕ)
    (ρ : (i : Fin l) → MatrixRep ℂ G (d i)) : (ConjClasses G → ℂ) →ₗ[ℂ] (Fin l → ℂ) :=
  LinearMap.pi fun i => pairWithClass (characterClass (ρ i).toRepresentation)

private theorem characterCoordinates_apply (χ : ConjClasses G → ℂ) (i : Fin l) :
    characterCoordinates d ρ χ i = classInnerProduct χ (characterClass (ρ i).toRepresentation) :=
  pairWithClass_apply _ _

private noncomputable def characterCombination (d : Fin l → ℕ)
    (ρ : (i : Fin l) → MatrixRep ℂ G (d i)) : (Fin l → ℂ) →ₗ[ℂ] (ConjClasses G → ℂ) :=
  Fintype.linearCombination ℂ fun i => characterClass (ρ i).toRepresentation

private theorem characterCoordinates_comp (h : IsCompleteMatrixFamily d ρ) :
    (characterCoordinates d ρ).comp (characterCombination d ρ) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  funext i
  change (characterCoordinates d ρ) (characterCombination d ρ a) i = a i
  rw [characterCombination, Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
  simp only [characterCoordinates_apply,
    characterFamily_orthogonal h, smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

private noncomputable def characterCoordinatesEquiv (h : IsCompleteMatrixFamily d ρ) :
    (ConjClasses G → ℂ) ≃ₗ[ℂ] (Fin l → ℂ) := by
  have hinj : Function.Injective (characterCoordinates d ρ) := by
    apply (injective_iff_map_eq_zero (characterCoordinates d ρ)).mpr
    intro χ hχ
    apply classFunction_eq_zero_of_orthogonal d ρ h χ
    intro i
    exact (characterCoordinates_apply χ i).symm.trans (congrFun hχ i)
  refine LinearEquiv.ofLinearMap _ _ (characterCoordinates_comp h) (LinearMap.ext fun χ => hinj ?_)
  exact DFunLike.congr_fun (characterCoordinates_comp h) (characterCoordinates d ρ χ)

/-- The irreducible characters of a complete family form a basis of class functions. -/
noncomputable def irreducibleCharacterBasis (h : IsCompleteMatrixFamily d ρ) :
    Basis (Fin l) ℂ (ConjClasses G → ℂ) :=
  Basis.ofEquivFun (characterCoordinatesEquiv h)

/-- The vectors of the character basis are the characters themselves. -/
theorem irreducibleCharacterBasis_apply (h : IsCompleteMatrixFamily d ρ) (i : Fin l) :
    irreducibleCharacterBasis h i = characterClass (ρ i).toRepresentation := by
  rw [irreducibleCharacterBasis, Basis.coe_ofEquivFun]
  change (characterCoordinatesEquiv h).symm (Pi.single i 1) = _
  apply (characterCoordinatesEquiv h).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change (Pi.single i 1 : Fin l → ℂ) j =
    characterCoordinates d ρ (characterClass (ρ i).toRepresentation) j
  rw [characterCoordinates_apply, characterFamily_orthogonal h, Pi.single_apply]
  by_cases hj : i = j
  · simp only [hj, ite_true]
  · simp only [hj, Ne.symm hj, ite_false]

/-- The size of a complete irreducible family equals the number of conjugacy classes. -/
theorem card_irreducibles_eq_card_conjClasses (h : IsCompleteMatrixFamily d ρ) :
    l = Nat.card (ConjClasses G) := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  have he := Module.finrank_eq_card_basis (irreducibleCharacterBasis h)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_eq_nat_card] at he
  exact he.symm

/-- The cardinality of a conjugacy class in a finite group. -/
noncomputable def conjugacyClassSize (a : ConjClasses G) : ℕ :=
  Nat.card {g : G // ConjClasses.mk g = a}

private theorem classInnerProduct_single (a : ConjClasses G) (χ : ConjClasses G → ℂ)
    [DecidableEq (ConjClasses G)] :
    classInnerProduct (Pi.single a 1) χ =
      (Nat.card G : ℂ)⁻¹ * (conjugacyClassSize a : ℂ) * star (χ a) := by
  classical
  let s := Finset.univ.filter fun g : G => ConjClasses.mk g = a
  have hcard : conjugacyClassSize a = s.card := by
    have he (g : G) : ConjClasses.mk g = a ↔ g ∈ s := by simp [s]
    exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) he)).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
  have hsum :
      (∑ g : G, (Pi.single a 1 : ConjClasses G → ℂ) (ConjClasses.mk g) *
        star (χ (ConjClasses.mk g))) =
        ∑ _g ∈ s, star (χ a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : ConjClasses.mk g = a <;> simp [h]
  rw [classInnerProduct, hsum, hcard, Finset.sum_const, nsmul_eq_mul, mul_assoc]

open scoped Classical in
/-- The columns of a complete character table are orthogonal, with the class-size
normalization at the column paired with its conjugate. -/
theorem column_orthogonality (h : IsCompleteMatrixFamily d ρ) (a b : ConjClasses G) :
    (Nat.card G : ℂ)⁻¹ * (conjugacyClassSize a : ℂ) *
      (∑ i, characterClass (ρ i).toRepresentation b * star (characterClass (ρ i).toRepresentation a)) =
        if b = a then 1 else 0 := by
  let f : ConjClasses G → ℂ := Pi.single a 1
  have he := congrArg (fun x : ConjClasses G → ℂ => x b)
    ((characterCoordinatesEquiv h).symm_apply_apply f)
  change (characterCombination d ρ (characterCoordinates d ρ f)) b = f b at he
  simp only [characterCombination, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, characterCoordinates_apply, f, classInnerProduct_single, Pi.single_apply] at he
  rw [← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- A complete irreducible family of the prescribed class count exists over the complex numbers. -/
theorem exists_completeMatrixFamily_card :
    ∃ (δ : Fin (Nat.card (ConjClasses G)) → ℕ)
      (π : (i : Fin (Nat.card (ConjClasses G))) → MatrixRep ℂ G (δ i)),
      IsCompleteMatrixFamily δ π := by
  obtain ⟨l', δ, π, hp⟩ := exists_completeMatrixFamily (K := ℂ) (G := G)
  have he := card_irreducibles_eq_card_conjClasses hp
  subst l'
  exact ⟨δ, π, hp⟩

/-- A family of pairwise inequivalent irreducibles with the full class count is complete. -/
theorem isCompleteMatrixFamily_of_card
    (hI : ∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (ρ i).toRepresentation.asModule)
    (hE : ∀ ⦃i j : Fin l⦄, i ≠ j →
      IsEmpty ((ρ i).toRepresentation.asModule ≃ₗ[MonoidAlgebra ℂ G] (ρ j).toRepresentation.asModule))
    (hc : l = Nat.card (ConjClasses G)) : IsCompleteMatrixFamily d ρ := by
  classical
  obtain ⟨δ, π, hp⟩ := exists_completeMatrixFamily_card (G := G)
  have hmatch (i : Fin l) :=
    let _ := hI i
    hp.exists_linearEquiv (ρ i).toRepresentation.asModule
  choose t ht using hmatch
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra he
    have e := ht j
    rw [← hij] at e
    exact (hE he).false ((ht i).some.trans e.some.symm)
  have hsurj : Function.Surjective t :=
    ((Fintype.bijective_iff_injective_and_card t).mpr ⟨hinj, by simpa only [Fintype.card_fin] using hc⟩).2
  refine { irreducible := hI, inequivalent := fun hne => hE hne, complete := fun I hI' => ?_ }
  obtain ⟨j, ⟨e⟩⟩ := hp.complete I hI'
  obtain ⟨i, rfl⟩ := hsurj j
  exact ⟨i, ⟨e.trans (ht i).some.symm⟩⟩

end OpenTanuki.RepresentationTheory
