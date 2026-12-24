import Catalogue.Support.GroupsTransforms
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Structures.MagmaAlgebra
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import OpenTanuki.RepresentationTheory.Matrix

/-! The linear and bilinear maps of a group algebra, with their values on the group basis.
The Fourier transform concatenates the matrix blocks in order, flattening each row by row. -/

namespace OpenTanuki.GroupTheory

open Module Structures RepresentationTheory
open scoped Matrix

variable {G : Type*} [Group G] {R : Type*} [CommRing R]

/-- The product in a group algebra as a bilinear map. -/
noncomputable def groupAlgebraMul (G R : Type*) [Group G] [CommRing R] :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  LinearMap.mul R (MonoidAlgebra R G)

/-- A product of basis elements is indexed by the product in the group. -/
@[simp] theorem groupAlgebraMul_apply (g h : G) :
    groupAlgebraMul G R (MonoidAlgebra.single g 1) (MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (g * h) 1 := by
  simp only [groupAlgebraMul, LinearMap.mul_apply', MonoidAlgebra.single_mul_single, one_mul]

/-- Conjugate all basis labels by the given group element. -/
noncomputable def conj (g : G) : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  (MonoidAlgebra.mapDomainLinearEquiv R R (MulAut.conj g).toEquiv).toLinearMap

/-- Conjugation of a basis element conjugates its label. -/
@[simp] theorem conj_apply (g h : G) (r : R) :
    conj g (MonoidAlgebra.single h r) = MonoidAlgebra.single (g * h * g⁻¹) r := by
  simp only [conj, LinearEquiv.coe_coe, MonoidAlgebra.mapDomainLinearEquiv_single,
    MulEquiv.toEquiv_eq_coe]
  rfl

/-- The bilinear action obtained by extending conjugation linearly in the conjugating element. -/
noncomputable def conjAction : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  (MonoidAlgebra.basis G R).constr R conj

/-- The contribution from a pair of basis elements in the bilinear conjugation action. -/
@[simp] theorem conjAction_apply (g h : G) :
    conjAction (MonoidAlgebra.single g (1 : R)) (MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (g * h * g⁻¹) 1 := by
  rw [← MonoidAlgebra.basis_apply R g]
  simp only [conjAction, Basis.constr_basis, conj_apply]

/-- The inversion map on a group algebra sends every group basis element to its inverse. -/
noncomputable def invol : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  (MonoidAlgebra.mapDomainLinearEquiv R R (Equiv.inv G)).toLinearMap

/-- The image of a singleton under the inversion map. -/
@[simp] theorem invol_apply (g : G) (r : R) :
    invol (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  simp only [invol, LinearEquiv.coe_coe, MonoidAlgebra.mapDomainLinearEquiv_single, Equiv.inv_apply]

/-- The bilinear commutator is the difference of the two ordered products. -/
noncomputable def commutatorMap : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  MagmaAlgebra.commutatorMap R

/-- On basis elements the commutator is the difference of the two corresponding group terms. -/
@[simp] theorem commutatorMap_apply (g h : G) :
    commutatorMap (MonoidAlgebra.single g (1 : R)) (MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (g * h) 1 - MonoidAlgebra.single (h * g) 1 := by
  simp only [commutatorMap, MagmaAlgebra.commutatorMap_apply, MonoidAlgebra.single_mul_single, one_mul]

private theorem basis_repr_single {n : ℕ} (e : G ≃ Fin n) (g : G) (r : R) (o : Fin n) :
    (MagmaAlgebra.basis R G e).repr (MonoidAlgebra.single g r) o = if e g = o then r else 0 := by
  classical
  simp only [MagmaAlgebra.basis, Catalogue.reindexBasis_repr, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← e.apply_eq_iff_eq, e.apply_symm_apply]
  by_cases h : e g = o <;> simp [h]

/-- The matrix entry of conjugation in the enumerated group basis. -/
theorem conj_basis_apply {n : ℕ} (e : G ≃ Fin n) (g : G) (i o : Fin n) :
    (MagmaAlgebra.basis R G e).repr (conj g (MagmaAlgebra.basis R G e i)) o =
      if e (g * e.symm i * g⁻¹) = o then 1 else 0 := by
  rw [MagmaAlgebra.basis_apply, conj_apply, basis_repr_single]

/-- The tensor entry of the bilinear conjugation action in the enumerated group basis. -/
theorem conjAction_basis_apply {n : ℕ} (e : G ≃ Fin n) (i j o : Fin n) :
    (MagmaAlgebra.basis R G e).repr
      (conjAction (MagmaAlgebra.basis R G e i) (MagmaAlgebra.basis R G e j)) o =
      if e (e.symm i * e.symm j * (e.symm i)⁻¹) = o then 1 else 0 := by
  rw [MagmaAlgebra.basis_apply, MagmaAlgebra.basis_apply, conjAction_apply, basis_repr_single]

/-- The matrix entry of inversion in the enumerated group basis. -/
theorem invol_basis_apply {n : ℕ} (e : G ≃ Fin n) (i o : Fin n) :
    (MagmaAlgebra.basis R G e).repr (invol (MagmaAlgebra.basis R G e i)) o =
      if e ((e.symm i)⁻¹) = o then 1 else 0 := by
  rw [MagmaAlgebra.basis_apply, invol_apply, basis_repr_single]

/-- The tensor entry of the commutator in the enumerated group basis. -/
theorem commutatorMap_basis_apply {n : ℕ} (e : G ≃ Fin n) (i j o : Fin n) :
    (MagmaAlgebra.basis R G e).repr
      (commutatorMap (MagmaAlgebra.basis R G e i) (MagmaAlgebra.basis R G e j)) o =
      (if e (e.symm i * e.symm j) = o then 1 else 0) -
        (if e (e.symm j * e.symm i) = o then 1 else 0) := by
  rw [MagmaAlgebra.basis_apply, MagmaAlgebra.basis_apply, commutatorMap_apply, map_sub,
    Finsupp.sub_apply, basis_repr_single, basis_repr_single]

private def splitFirst {k : ℕ} (P : Fin (k + 1) → Type) :
    (Σ i, P i) ≃ P 0 ⊕ (Σ i : Fin k, P i.succ) where
  toFun x := Fin.cases (motive := fun i => P i → _) Sum.inl (fun i a => .inr ⟨i, a⟩) x.1 x.2
  invFun
    | .inl a => ⟨0, a⟩
    | .inr ⟨i, a⟩ => ⟨i.succ, a⟩
  left_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
  right_inv := by rintro (a | ⟨i, a⟩) <;> simp only [Fin.cases_zero, Fin.cases_succ]

/-- The indices of a ragged family of coordinate blocks in increasing block and coordinate order. -/
def blockIndex : (k : ℕ) → (d : Fin k → ℕ) → (Σ i, Fin (d i)) ≃ Fin (∑ i, d i)
  | 0, d => (Equiv.equivOfIsEmpty _ (Fin 0)).trans (finCongr (by simp))
  | k + 1, d =>
    (splitFirst (fun i => Fin (d i))).trans
      ((Equiv.sumCongr (Equiv.refl _) (blockIndex k (d ∘ Fin.succ))).trans
        (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ d).symm)))

variable {k : ℕ}

/-- The matrix-valued Fourier map is an algebra homomorphism for any representation family. -/
noncomputable def fourierAlgHom (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) R) :
    MonoidAlgebra R G →ₐ[R] ((i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) R) :=
  MonoidAlgebra.lift R _ G
    { toFun := fun g i => ρ i g
      map_one' := funext fun i => map_one (ρ i)
      map_mul' := fun g h => funext fun i => map_mul (ρ i) g h }

/-- The algebra homomorphism is the linear extension of the representation matrices. -/
theorem fourierAlgHom_toLinearMap (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) R) :
    (fourierAlgHom d ρ).toLinearMap = Catalogue.matrixValuesExtension d (fun i g => ρ i g) := by
  apply (MonoidAlgebra.basis G R).ext
  intro g
  funext i
  simp only [MonoidAlgebra.basis_apply, AlgHom.toLinearMap_apply, fourierAlgHom,
    MonoidAlgebra.lift_single, Pi.smul_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    Catalogue.matrixValuesExtension_single]

/-- Matrix coordinates concatenated block by block, row by row within each block. -/
def flattenBlocks (d : Fin k → ℕ) :
    ((i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) R) →ₗ[R] (Fin (∑ i, d i * d i) → R) where
  toFun a j :=
    let p := (blockIndex k (fun i => d i * d i)).symm j
    vecOfMatrix (a p.1) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A coordinate of the concatenation reads the indicated entry of the indicated matrix. -/
theorem flattenBlocks_apply (d : Fin k → ℕ)
    (a : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) R)
    (i : Fin k) (j l : Fin (d i)) :
    flattenBlocks d a (blockIndex k (fun t => d t * d t) ⟨i, finProdFinEquiv (j, l)⟩) =
      a i j l := by
  let e := blockIndex k (fun t => d t * d t)
  let f : (Σ t, Fin (d t * d t)) → R := fun p => vecOfMatrix (a p.1) p.2
  change f (e.symm (e ⟨i, finProdFinEquiv (j, l)⟩)) = a i j l
  rw [Equiv.symm_apply_apply]
  change a i (finProdFinEquiv.symm (finProdFinEquiv (j, l))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j, l))).2 = a i j l
  rw [Equiv.symm_apply_apply]

/-- Row-major concatenation is a bijection from the matrix blocks to the coordinate vector. -/
theorem flattenBlocks_bijective (d : Fin k → ℕ) : Function.Bijective (flattenBlocks (R := R) d) := by
  let e := blockIndex k (fun i => d i * d i)
  constructor
  · intro a b h
    funext i j l
    have he := congrFun h (e ⟨i, finProdFinEquiv (j, l)⟩)
    simpa only [e, flattenBlocks_apply] using he
  · intro v
    refine ⟨fun i j l => v (e ⟨i, finProdFinEquiv (j, l)⟩), ?_⟩
    funext p
    obtain ⟨⟨i, t⟩, rfl⟩ := e.surjective p
    obtain ⟨⟨j, l⟩, rfl⟩ := (@finProdFinEquiv (d i) (d i)).surjective t
    exact flattenBlocks_apply d _ i j l

/-- The Fourier map obtained by linearly extending the matrix representations. -/
noncomputable def fourier (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) R) :
    MonoidAlgebra R G →ₗ[R] (Fin (∑ i, d i * d i) → R) :=
  flattenBlocks d ∘ₗ Catalogue.matrixValuesExtension d (fun i g => ρ i g)

/-- Each Fourier matrix entry is the linear combination of the corresponding representation entries. -/
theorem fourier_apply [Fintype G] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) R)
    (x : MonoidAlgebra R G) (i : Fin k) (j l : Fin (d i)) :
    fourier d ρ x (blockIndex k (fun t => d t * d t) ⟨i, finProdFinEquiv (j, l)⟩) =
      (∑ g : G, x.coeff g • ρ i g) j l := by
  rw [fourier, LinearMap.comp_apply, flattenBlocks_apply, Catalogue.matrixValuesExtension_apply]

/-- Each column of the Fourier matrix lists the representation matrices of one group element. -/
theorem fourier_basis_apply {n : ℕ} (e : G ≃ Fin n) (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) R)
    (g : Fin n) (i : Fin k) (j l : Fin (d i)) :
    fourier d ρ (MagmaAlgebra.basis R G e g)
        (blockIndex k (fun t => d t * d t) ⟨i, finProdFinEquiv (j, l)⟩) = ρ i (e.symm g) j l := by
  rw [fourier, LinearMap.comp_apply, flattenBlocks_apply, MagmaAlgebra.basis_apply,
    Catalogue.matrixValuesExtension_single, one_smul]

private theorem matrixRepresentation_smul {K : Type*} [Field K] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K)
    (a : MonoidAlgebra K G) (i : Fin k) (v : (MatrixRep.toRepresentation (ρ i)).asModule) :
    (MatrixRep.toRepresentation (ρ i)).asModuleEquiv (a • v) =
      fourierAlgHom d ρ a i *ᵥ (MatrixRep.toRepresentation (ρ i)).asModuleEquiv v := by
  have h : (MatrixRep.toRepresentation (ρ i)).asAlgebraHom =
      Matrix.toLinAlgEquiv'.toAlgHom.comp
        ((Pi.evalAlgHom K _ i).comp (fourierAlgHom d ρ)) := by
    apply AlgHom.toLinearMap_injective
    apply (MonoidAlgebra.basis G K).ext
    intro g
    simp [MonoidAlgebra.basis_apply, fourierAlgHom, MatrixRep.toRepresentation]
  rw [Representation.asModuleEquiv_map_smul, h]
  rfl

/-- A complete, irredundant family of irreducible matrix representations of the group.
Completeness can be tested on the simple left ideals of the regular module. -/
structure IsCompleteMatrixFamily {K : Type*} [Field K] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) : Prop where
  irreducible (i : Fin k) : IsSimpleModule (MonoidAlgebra K G) (MatrixRep.toRepresentation (ρ i)).asModule
  inequivalent {i j : Fin k} (h : i ≠ j) :
    IsEmpty ((MatrixRep.toRepresentation (ρ i)).asModule ≃ₗ[MonoidAlgebra K G]
      (MatrixRep.toRepresentation (ρ j)).asModule)
  complete (I : Ideal (MonoidAlgebra K G)) (h : IsSimpleModule (MonoidAlgebra K G) I) :
    ∃ i : Fin k, Nonempty (I ≃ₗ[MonoidAlgebra K G] (MatrixRep.toRepresentation (ρ i)).asModule)

/-- In the semisimple case, every simple module is represented by the complete family. -/
theorem IsCompleteMatrixFamily.exists_linearEquiv {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] {d : Fin k → ℕ}
    {ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K} (h : IsCompleteMatrixFamily d ρ)
    (W : Type*) [AddCommGroup W] [Module (MonoidAlgebra K G) W]
    [IsSimpleModule (MonoidAlgebra K G) W] :
    ∃ i, Nonempty (W ≃ₗ[MonoidAlgebra K G] (MatrixRep.toRepresentation (ρ i)).asModule) := by
  let A := MonoidAlgebra K G
  have := IsSimpleModule.nontrivial A W
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let f := LinearMap.toSpanSingleton A W w
  obtain ⟨I, ⟨hI⟩⟩ := IsSemisimpleModule.exists_submodule_linearEquiv_quotient (LinearMap.ker f)
  let e : W ≃ₗ[A] I := (LinearMap.quotKerEquivOfSurjective f
    (IsSimpleModule.toSpanSingleton_surjective A hw)).symm.trans hI.symm
  obtain ⟨i, ⟨e'⟩⟩ := h.complete I (e.isSimpleModule_iff.mp inferInstance)
  exact ⟨i, ⟨e.trans e'⟩⟩

private theorem end_pi_apply {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (V : Fin k → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower K A (V i)]
    [∀ i, IsSimpleModule A (V i)]
    (h : ∀ ⦃i j⦄, i ≠ j → IsEmpty (V i ≃ₗ[A] V j))
    (hsplit : ∀ i, Function.Bijective (algebraMap K (Module.End A (V i))))
    (f : End A (∀ i, V i)) (i : Fin k) :
    ∃ c : K, ∀ x : (∀ i, V i), f x i = c • x i := by
  let f₀ (j : Fin k) : V j →ₗ[A] V i :=
    (LinearMap.proj i).comp (f.comp (LinearMap.single A V j))
  have hzero (j : Fin k) (hji : j ≠ i) : f₀ j = 0 := by
    by_contra hf
    exact (h hji).false (LinearEquiv.ofBijective (f₀ j) (LinearMap.bijective_of_ne_zero hf))
  obtain ⟨c, hc⟩ := (hsplit i).2 (f₀ i)
  refine ⟨c, fun x => ?_⟩
  have hsum : f x i = ∑ j, f₀ j (x j) := by
    conv_lhs => rw [← LinearMap.sum_single_apply V x]
    simp only [map_sum, Finset.sum_apply, f₀, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply]
  rw [hsum, Finset.sum_eq_single i]
  · rw [← hc]
    rfl
  · intro j _ hji
    rw [hzero j hji, LinearMap.zero_apply]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

/-- Each member of a family of matrix representations is split: every endomorphism of it as a
module over the group algebra is multiplication by a scalar. -/
def IsSplitMatrixFamily {K : Type*} [Field K] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) : Prop :=
  ∀ i, Function.Bijective (algebraMap K
    (Module.End (MonoidAlgebra K G) (MatrixRep.toRepresentation (ρ i)).asModule))

/-- Over an algebraically closed field every family of irreducible matrix representations is
split, by Schur's lemma. -/
theorem isSplitMatrixFamily_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K)
    (hirr : ∀ i, IsSimpleModule (MonoidAlgebra K G) (MatrixRep.toRepresentation (ρ i)).asModule) :
    IsSplitMatrixFamily d ρ := fun i =>
  let _ := hirr i
  IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K

/-- The Fourier map of a split family of pairwise inequivalent irreducible representations is
surjective. -/
theorem fourierAlgHom_surjective_of_split {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K)
    (hirr : ∀ i, IsSimpleModule (MonoidAlgebra K G) (MatrixRep.toRepresentation (ρ i)).asModule)
    (hineq : ∀ {i j : Fin k}, i ≠ j →
      IsEmpty ((MatrixRep.toRepresentation (ρ i)).asModule ≃ₗ[MonoidAlgebra K G]
        (MatrixRep.toRepresentation (ρ j)).asModule))
    (hsplit : IsSplitMatrixFamily d ρ) :
    Function.Surjective (fourierAlgHom d ρ) := by
  classical
  let A := MonoidAlgebra K G
  let V (i : Fin k) := (MatrixRep.toRepresentation (ρ i)).asModule
  let M := (i : Fin k) → V i
  let _ (i : Fin k) : IsSimpleModule A (V i) := hirr i
  let e (i : Fin k) := (MatrixRep.toRepresentation (ρ i)).asModuleEquiv
  intro B
  let F (i : Fin k) : V i →ₗ[K] V i :=
    (e i).symm.toLinearMap.comp ((Matrix.toLinAlgEquiv' (B i)).comp (e i).toLinearMap)
  let T : End (End A M) M :=
    { toFun := fun x i => F i (x i)
      map_add' := fun x y => funext fun i => map_add (F i) (x i) (y i)
      map_smul' := fun f x => funext fun i => by
        obtain ⟨c, hc⟩ := end_pi_apply (K := K) (A := A) V
          (fun _ _ hne => hineq hne) hsplit f i
        change F i (f x i) = f (fun j => F j (x j)) i
        rw [hc x, hc (fun j => F j (x j)), map_smul] }
  let _ : Module.Finite (End A M) M := Module.Finite.of_restrictScalars_finite K _ _
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := M) T
  refine ⟨a, funext fun i => Matrix.toLinAlgEquiv'.injective (LinearMap.ext fun v => ?_)⟩
  have hv := congrArg (fun f : End (End A M) M => f (Pi.single i ((e i).symm v)) i) ha
  change a • Pi.single i ((e i).symm v) i = F i (Pi.single i ((e i).symm v) i) at hv
  rw [Pi.single_eq_same] at hv
  have he := congrArg (e i) hv
  change (MatrixRep.toRepresentation (ρ i)).asModuleEquiv (a • (e i).symm v) = _ at he
  rw [matrixRepresentation_smul d ρ] at he
  simpa only [F, e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Matrix.toLinAlgEquiv'_apply] using he

private theorem fourierAlgHom_injective {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (h : IsCompleteMatrixFamily d ρ) :
    Function.Injective (fourierAlgHom d ρ) := by
  classical
  let A := MonoidAlgebra K G
  let V (i : Fin k) := (MatrixRep.toRepresentation (ρ i)).asModule
  let e (i : Fin k) := (MatrixRep.toRepresentation (ρ i)).asModuleEquiv
  apply (injective_iff_map_eq_zero (fourierAlgHom d ρ)).mpr
  intro a ha
  have hz (i : Fin k) (v : V i) : a • v = 0 := by
    apply (e i).injective
    rw [matrixRepresentation_smul d ρ, ha]
    simp
  have ha' : a ∈ Module.annihilator A A := by
    rw [← Submodule.annihilator_top, ← IsSemisimpleModule.sSup_simples_eq_top A A,
      sSup_eq_iSup', Submodule.annihilator_iSup, Submodule.mem_iInf]
    intro I
    obtain ⟨i, ⟨f⟩⟩ := h.complete I.1 I.2
    exact Module.mem_annihilator.mpr fun v => f.injective (by rw [map_smul, hz, map_zero])
  simpa using Module.mem_annihilator.mp ha' (1 : A)

/-- The Fourier map of a complete split family is bijective. -/
theorem fourierAlgHom_bijective_of_split {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (h : IsCompleteMatrixFamily d ρ)
    (hsplit : IsSplitMatrixFamily d ρ) :
    Function.Bijective (fourierAlgHom d ρ) :=
  ⟨fourierAlgHom_injective d ρ h,
    fourierAlgHom_surjective_of_split d ρ h.irreducible h.inequivalent hsplit⟩

/-- The Fourier map of a split family of pairwise inequivalent irreducible representations whose
degrees satisfy `∑ d_i² = |G|` is bijective. -/
theorem fourierAlgHom_bijective_of_card {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K)
    (hirr : ∀ i, IsSimpleModule (MonoidAlgebra K G) (MatrixRep.toRepresentation (ρ i)).asModule)
    (hineq : ∀ {i j : Fin k}, i ≠ j →
      IsEmpty ((MatrixRep.toRepresentation (ρ i)).asModule ≃ₗ[MonoidAlgebra K G]
        (MatrixRep.toRepresentation (ρ j)).asModule))
    (hsplit : IsSplitMatrixFamily d ρ) (hcard : Fintype.card G = ∑ i, d i ^ 2) :
    Function.Bijective (fourierAlgHom d ρ) := by
  have hsurj := fourierAlgHom_surjective_of_split d ρ hirr hineq hsplit
  have hdim : Module.finrank K (MonoidAlgebra K G) =
      Module.finrank K ((i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) K) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G K), Module.finrank_pi_fintype, hcard]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, pow_two]
  have hinj : Function.Injective (fourierAlgHom d ρ).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

private theorem fourierAlgHom_bijective {K : Type*} [Field K] [IsAlgClosed K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (h : IsCompleteMatrixFamily d ρ) :
    Function.Bijective (fourierAlgHom d ρ) :=
  fourierAlgHom_bijective_of_split d ρ h (isSplitMatrixFamily_of_isAlgClosed d ρ h.irreducible)

/-- The Fourier algebra equivalence for a complete split family of irreducibles. -/
noncomputable def fourierAlgEquivOfSplit {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (h : IsCompleteMatrixFamily d ρ)
    (hsplit : IsSplitMatrixFamily d ρ) :
    MonoidAlgebra K G ≃ₐ[K] ((i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) K) :=
  AlgEquiv.ofBijective (fourierAlgHom d ρ) (fourierAlgHom_bijective_of_split d ρ h hsplit)

/-- The Fourier algebra equivalence for a split family of pairwise inequivalent irreducibles
with `∑ d_i² = |G|`. -/
noncomputable def fourierAlgEquivOfCard {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K)
    (hirr : ∀ i, IsSimpleModule (MonoidAlgebra K G) (MatrixRep.toRepresentation (ρ i)).asModule)
    (hineq : ∀ {i j : Fin k}, i ≠ j →
      IsEmpty ((MatrixRep.toRepresentation (ρ i)).asModule ≃ₗ[MonoidAlgebra K G]
        (MatrixRep.toRepresentation (ρ j)).asModule))
    (hsplit : IsSplitMatrixFamily d ρ) (hcard : Fintype.card G = ∑ i, d i ^ 2) :
    MonoidAlgebra K G ≃ₐ[K] ((i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) K) :=
  AlgEquiv.ofBijective (fourierAlgHom d ρ)
    (fourierAlgHom_bijective_of_card d ρ hirr hineq hsplit hcard)

/-- The coordinate Fourier transform of a split family of pairwise inequivalent irreducibles with
`∑ d_i² = |G|` is bijective. -/
theorem fourier_bijective_of_card {K : Type*} [Field K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K)
    (hirr : ∀ i, IsSimpleModule (MonoidAlgebra K G) (MatrixRep.toRepresentation (ρ i)).asModule)
    (hineq : ∀ {i j : Fin k}, i ≠ j →
      IsEmpty ((MatrixRep.toRepresentation (ρ i)).asModule ≃ₗ[MonoidAlgebra K G]
        (MatrixRep.toRepresentation (ρ j)).asModule))
    (hsplit : IsSplitMatrixFamily d ρ) (hcard : Fintype.card G = ∑ i, d i ^ 2) :
    Function.Bijective (fourier d ρ) := by
  have he : fourier d ρ = flattenBlocks d ∘ₗ
      (fourierAlgEquivOfCard d ρ hirr hineq hsplit hcard).toLinearMap := by
    rw [fourier, ← fourierAlgHom_toLinearMap]
    rfl
  rw [he]
  exact (flattenBlocks_bijective d).comp (fourierAlgEquivOfCard d ρ hirr hineq hsplit hcard).bijective

/-- The Fourier algebra equivalence for the given complete family of irreducibles. -/
noncomputable def fourierAlgEquiv {K : Type*} [Field K] [IsAlgClosed K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (h : IsCompleteMatrixFamily d ρ) :
    MonoidAlgebra K G ≃ₐ[K] ((i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) K) :=
  AlgEquiv.ofBijective (fourierAlgHom d ρ) (fourierAlgHom_bijective d ρ h)

/-- The coordinate Fourier map flattens the matrix blocks of the supplied-family equivalence. -/
theorem fourier_eq_flatten_fourierAlgEquiv {K : Type*} [Field K] [IsAlgClosed K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (h : IsCompleteMatrixFamily d ρ) :
    fourier d ρ = flattenBlocks d ∘ₗ (fourierAlgEquiv d ρ h).toLinearMap := by
  rw [fourier, ← fourierAlgHom_toLinearMap]
  rfl

/-- The coordinate Fourier transform for the supplied family is bijective. -/
theorem fourier_bijective {K : Type*} [Field K] [IsAlgClosed K] [Fintype G]
    [NeZero (Nat.card G : K)] (d : Fin k → ℕ)
    (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (h : IsCompleteMatrixFamily d ρ) :
    Function.Bijective (fourier d ρ) := by
  rw [fourier_eq_flatten_fourierAlgEquiv d ρ h]
  exact (flattenBlocks_bijective d).comp (fourierAlgEquiv d ρ h).bijective

end OpenTanuki.GroupTheory
