import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OpenTanuki.RepresentationTheory.Matrix

/-! Matrices of representation constructions in the bases induced by the input bases.
Exterior powers use the increasing wedges of basis vectors and symmetric powers use the monomials
in the corresponding variables. Induced representations use an ordered family of coset
representatives together with a basis for the representation of the subgroup. -/

namespace OpenTanuki.RepresentationTheory

open Module
open scoped DirectSum TensorProduct

section DirectSum

variable {k G I : Type*} [CommSemiring k] [Monoid G]
variable {V : I → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
variable {J : I → Type*}

private theorem directSumBasis_repr (b : ∀ i, Basis (J i) k (V i))
    (x : ⨁ i, V i) (i : Σ i, J i) :
    (DFinsupp.basis b).repr x i = (b i.1).repr (x i.1) i.2 := rfl

variable [DecidableEq I]

private theorem directSumBasis_apply (b : ∀ i, Basis (J i) k (V i)) (j : Σ i, J i) :
    DFinsupp.basis b j = DirectSum.lof k I V j.1 (b j.1 j.2) := by
  classical
  rcases j with ⟨j, b_j⟩
  apply (DFinsupp.basis b).repr.injective
  ext ⟨i, b_i⟩
  rw [Basis.repr_self, directSumBasis_repr]
  by_cases h : i = j
  · subst i
    change _ = (b j).repr (DFinsupp.single j (b j b_j) j) b_i
    simp [Finsupp.single_apply]
  · change _ = (b i).repr (DFinsupp.single j (b j b_j) i) b_i
    simp [DFinsupp.single_eq_of_ne h, h]

variable [Fintype I] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- The block on each summand of a direct sum is the matrix for that summand. -/
theorem directSum_toMatrix_diag (ρ : ∀ i, Representation k G (V i))
    (b : ∀ i, Basis (J i) k (V i)) (g : G) (a : I) (i j : J a) :
    LinearMap.toMatrix (DFinsupp.basis b) (DFinsupp.basis b) (Representation.directSum ρ g)
        ⟨a, i⟩ ⟨a, j⟩ =
      LinearMap.toMatrix (b a) (b a) (ρ a g) i j := by
  rw [LinearMap.toMatrix_apply, directSumBasis_repr, directSumBasis_apply]
  change (b a).repr (ρ a g (DFinsupp.single a (b a j) a)) i = _
  rw [DFinsupp.single_eq_same, LinearMap.toMatrix_apply]

/-- A direct sum has zero matrix entries between distinct summands. -/
theorem directSum_toMatrix_offDiag (ρ : ∀ i, Representation k G (V i))
    (b : ∀ i, Basis (J i) k (V i)) (g : G) {a c : I} (h : a ≠ c)
    (i : J a) (j : J c) :
    LinearMap.toMatrix (DFinsupp.basis b) (DFinsupp.basis b) (Representation.directSum ρ g)
        ⟨a, i⟩ ⟨c, j⟩ = 0 := by
  rw [LinearMap.toMatrix_apply, directSumBasis_repr, directSumBasis_apply]
  change (b a).repr (ρ a g (DFinsupp.single c (b c j) a)) i = _
  rw [DFinsupp.single_eq_of_ne h, map_zero, map_zero, Finsupp.zero_apply]

end DirectSum

section Product

variable {k G V W I J : Type*} [CommSemiring k] [Monoid G]
variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (b : Basis I k V) (c : Basis J k W)
variable (ρ : Representation k G V) (σ : Representation k G W)

/-- The matrix of a binary direct sum is block diagonal in the concatenated bases. -/
theorem prod_toMatrix (g : G) :
    LinearMap.toMatrix (b.prod c) (b.prod c) (ρ.prod σ g) =
      Matrix.fromBlocks (LinearMap.toMatrix b b (ρ g)) 0 0
        (LinearMap.toMatrix c c (σ g)) := by
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply]

/-- The matrix of a tensor product is the Kronecker product in the paired basis. -/
theorem tprod_toMatrix_apply (g : G) (i j : I × J) :
    LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) (ρ.tprod σ g) i j =
      LinearMap.toMatrix b b (ρ g) i.1 j.1 * LinearMap.toMatrix c c (σ g) i.2 j.2 := by
  rcases i with ⟨i, u⟩
  rcases j with ⟨j, v⟩
  simp [LinearMap.toMatrix_apply, smul_eq_mul, mul_comm]

end Product

section DualAndHom

variable {k G V W I J : Type*} [CommSemiring k] [Group G]
variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (b : Basis I k V) (c : Basis J k W)
variable (ρ : Representation k G V) (σ : Representation k G W)

/-- The contragredient acts by the transpose of the inverse group element's matrix. -/
theorem dual_toMatrix (g : G) :
    LinearMap.toMatrix b.dualBasis b.dualBasis (ρ.dual g) =
      (LinearMap.toMatrix b b (ρ g⁻¹)).transpose := by
  ext i j
  simp [LinearMap.toMatrix_apply, Module.Dual.transpose_apply]

/-- The action on Hom has the codomain matrix and the contragredient domain matrix as factors. -/
theorem linHom_toMatrix_apply (g : G) (i j : J × I) :
    LinearMap.toMatrix (b.linearMap c) (b.linearMap c) (ρ.linHom σ g) i j =
      LinearMap.toMatrix c c (σ g) i.1 j.1 *
        LinearMap.toMatrix b b (ρ g⁻¹) j.2 i.2 := by
  rw [LinearMap.toMatrix_apply, Basis.linearMap_repr_apply, LinearMap.toMatrix_apply,
    Representation.linHom_apply]
  have hf : b.linearMap c j = (b.coord j.2).smulRight (c j.1) := by
    apply b.ext
    intro t
    by_cases h : j.2 = t
    · subst t
      simp [Basis.linearMap_apply_apply, Basis.coord_apply]
    · simp [Basis.linearMap_apply_apply, Basis.coord_apply, h]
  rw [hf]
  change LinearMap.toMatrix b c (σ g ∘ₗ (b.coord j.2).smulRight (c j.1) ∘ₗ ρ g⁻¹) i.1 i.2 = _
  simp [LinearMap.toMatrix_apply, smul_eq_mul, mul_comm]

end DualAndHom

section Restriction

variable {k G H V I : Type*} [CommSemiring k] [Monoid G] [Monoid H]
variable [AddCommMonoid V] [Module k V] [Fintype I] [DecidableEq I]

/-- Restriction along a monoid homomorphism evaluates the original matrix at the image. -/
theorem restrict_toMatrix (b : Basis I k V) (ρ : Representation k G V)
    (f : H →* G) (h : H) :
    LinearMap.toMatrix b b ((ρ.comp f) h) = LinearMap.toMatrix b b (ρ (f h)) := rfl

end Restriction

/-- Inflation along a normal quotient uses the matrix of the quotient class. -/
theorem inflate_toMatrix {k G V I : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [Module k V] [Fintype I] [DecidableEq I]
    (N : Subgroup G) [N.Normal] (b : Basis I k V) (ρ : Representation k (G ⧸ N) V) (g : G) :
    LinearMap.toMatrix b b ((ρ.comp (QuotientGroup.mk' N)) g) =
      LinearMap.toMatrix b b (ρ (g : G ⧸ N)) := rfl

section ExteriorPower

variable {k G V I : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation acts on the exterior power by applying its action to every wedge factor. -/
noncomputable def exteriorPower (ρ : Representation k G V) (n : ℕ) :
    Representation k G (⋀[k]^n V) where
  toFun g := exteriorPower.map n (ρ g)
  map_one' := by
    change exteriorPower.map n (ρ 1) = LinearMap.id
    rw [map_one, Module.End.one_eq_id, exteriorPower.map_id]
  map_mul' g h := by
    rw [map_mul, Module.End.mul_eq_comp, exteriorPower.map_comp, Module.End.mul_eq_comp]

open Set.powersetCard in
/-- The entries of the exterior-power matrix are the minors with increasing row and column indices. -/
theorem exteriorPower_toMatrix_apply [LinearOrder I] [Fintype I]
    (b : Basis I k V) (ρ : Representation k G V) (n : ℕ)
    (g : G) (i j : Set.powersetCard I n) :
    LinearMap.toMatrix (b.exteriorPower n) (b.exteriorPower n) (exteriorPower ρ n g) i j =
      (Matrix.of fun a d : Fin n =>
        LinearMap.toMatrix b b (ρ g) (ofFinEmbEquiv.symm i a) (ofFinEmbEquiv.symm j d)).det := by
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family]
  change exteriorPower.ιMultiDual k n b i
    (exteriorPower.map n (ρ g) (exteriorPower.ιMulti k n (b ∘ ofFinEmbEquiv.symm j))) = _
  rw [← LinearMap.compAlternatingMap_apply, exteriorPower.map_comp_ιMulti, AlternatingMap.compLinearMap_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext a d
  simp only [Matrix.transpose_apply, Matrix.of_apply, Basis.coord_apply, Function.comp_apply,
    LinearMap.toMatrix_apply]

end ExteriorPower

section SymmetricPower

open MvPolynomial

variable {k G V I : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

private noncomputable def symmetricSubstitution (b : Basis I k V) (f : V →ₗ[k] V) :
    MvPolynomial I k →ₐ[k] MvPolynomial I k :=
  aeval fun i => b.constr k X (f (b i))

private theorem symmetricSubstitution_X (b : Basis I k V) (f : V →ₗ[k] V) (i : I) :
    symmetricSubstitution b f (X i) = b.constr k X (f (b i)) := aeval_X _ _

private theorem symmetricSubstitution_constr (b : Basis I k V) (f : V →ₗ[k] V) (x : V) :
    symmetricSubstitution b f (b.constr k X x) = b.constr k X (f x) := by
  have h :
      (symmetricSubstitution b f).toLinearMap ∘ₗ b.constr k X =
        b.constr k X ∘ₗ f := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, Basis.constr_basis, AlgHom.toLinearMap_apply,
      symmetricSubstitution_X]
  exact LinearMap.congr_fun h x

private theorem symmetricSubstitution_id (b : Basis I k V) :
    symmetricSubstitution b LinearMap.id = AlgHom.id k (MvPolynomial I k) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [symmetricSubstitution_X, LinearMap.id_apply, Basis.constr_basis, AlgHom.id_apply]

private theorem symmetricSubstitution_comp (b : Basis I k V) (f h : V →ₗ[k] V) :
    symmetricSubstitution b (f ∘ₗ h) =
      (symmetricSubstitution b f).comp (symmetricSubstitution b h) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [symmetricSubstitution_X, LinearMap.comp_apply, AlgHom.comp_apply,
    symmetricSubstitution_constr]

private theorem symmetricSubstitution_homogeneous (b : Basis I k V) (f : V →ₗ[k] V)
    {p : MvPolynomial I k} {n : ℕ} (hp : p.IsHomogeneous n) :
    (symmetricSubstitution b f p).IsHomogeneous n := by
  rw [symmetricSubstitution, aeval_def, MvPolynomial.algebraMap_eq]
  have h (i : I) : (b.constr k (X (R := k)) (f (b i))).IsHomogeneous 1 := by
    rw [Basis.constr_apply, Finsupp.sum]
    apply IsHomogeneous.sum
    intro j _
    rw [smul_eq_C_mul]
    exact isHomogeneous_C_mul_X _ _
  simpa only [one_mul] using hp.eval₂ C _ (isHomogeneous_C I) h

/-- The symmetric power acts on homogeneous polynomials by substitution on the basis variables. -/
noncomputable def symmetricPower (b : Basis I k V) (ρ : Representation k G V) (n : ℕ) :
    Representation k G (homogeneousSubmodule I k n) where
  toFun g := (symmetricSubstitution b (ρ g)).toLinearMap.restrict
    fun _ hp => symmetricSubstitution_homogeneous b (ρ g) hp
  map_one' := by
    ext p : 1
    apply Subtype.ext
    change symmetricSubstitution b (ρ 1) p.1 = p.1
    rw [map_one, Module.End.one_eq_id, symmetricSubstitution_id, AlgHom.id_apply]
  map_mul' g h := by
    ext p : 1
    apply Subtype.ext
    change symmetricSubstitution b (ρ (g * h)) p.1 =
      symmetricSubstitution b (ρ g) (symmetricSubstitution b (ρ h) p.1)
    rw [map_mul, Module.End.mul_eq_comp, symmetricSubstitution_comp, AlgHom.comp_apply]

/-- The symmetric-power action agrees with the induced map of the symmetric algebra. -/
theorem symmetricPower_apply_via_symmetricAlgebra (b : Basis I k V) (ρ : Representation k G V)
    {n : ℕ} (g : G) (p : homogeneousSubmodule I k n) :
    (symmetricPower b ρ n g p).1 =
      SymmetricAlgebra.equivMvPolynomial b
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι k V ∘ₗ ρ g)
          ((SymmetricAlgebra.equivMvPolynomial b).symm p.1)) := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hc : b.constr k (X (R := k)) =
      e.toLinearMap ∘ₗ SymmetricAlgebra.ι k V := by
    apply b.ext
    intro i
    exact (b.constr_basis k X i).trans (SymmetricAlgebra.equivMvPolynomial_ι_apply b i).symm
  have he : symmetricSubstitution b (ρ g) =
      e.toAlgHom.comp ((SymmetricAlgebra.lift (SymmetricAlgebra.ι k V ∘ₗ ρ g)).comp
        e.symm.toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [symmetricSubstitution_X, hc]
    change e (SymmetricAlgebra.ι k V (ρ g (b i))) =
      e (SymmetricAlgebra.lift (SymmetricAlgebra.ι k V ∘ₗ ρ g) (e.symm (X i)))
    rw [show e.symm (X i) = SymmetricAlgebra.ι k V (b i) from
      SymmetricAlgebra.equivMvPolynomial_symm_X b i, SymmetricAlgebra.lift_ι_apply]
    rfl
  exact congrArg (fun f : MvPolynomial I k →ₐ[k] MvPolynomial I k => f p.1) he

/-- Degree-constrained exponent vectors are enumerated by the finite-sum antidiagonal. -/
instance symmetricPowerIndexFintype (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    Fintype {d : I →₀ ℕ // d.degree = n} :=
  Fintype.ofFinset (Finset.univ.finsuppAntidiag n) (fun d => by
    change _ ↔ d.degree = n
    simp [Finsupp.degree_eq_sum])

/-- The basis of the symmetric power consists of the monomials of the given degree. -/
noncomputable def symmetricPowerBasis (k : Type*) [CommSemiring k] (I : Type*) (n : ℕ) :
    Basis {d : I →₀ ℕ // d.degree = n} k (homogeneousSubmodule I k n) :=
  (basisRestrictSupport k {d | d.degree = n}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported I k n).symm)

/-- Coordinates in the monomial basis are the coefficients of the polynomial. -/
theorem symmetricPowerBasis_repr {n : ℕ} (p : homogeneousSubmodule I k n)
    (d : {d : I →₀ ℕ // d.degree = n}) :
    (symmetricPowerBasis k I n).repr p d = p.1.coeff d.1 := rfl

/-- The basis vector for an exponent vector is the corresponding monomial. -/
@[simp] theorem symmetricPowerBasis_apply {n : ℕ} (d : {d : I →₀ ℕ // d.degree = n}) :
    (symmetricPowerBasis k I n d).1 = monomial d.1 1 := by
  classical
  have hp : (monomial d.1 (1 : k)).IsHomogeneous n := isHomogeneous_monomial 1 d.2
  let p : homogeneousSubmodule I k n := ⟨monomial d.1 1, hp⟩
  change (symmetricPowerBasis k I n d).1 = p.1
  apply congrArg Subtype.val
  apply (symmetricPowerBasis k I n).repr.injective
  ext i
  simp [Basis.repr_self, symmetricPowerBasis_repr, Finsupp.single_apply, coeff_monomial,
    Subtype.ext_iff, p]

/-- The symmetric-power matrix entries are coefficients of products of the transformed variables. -/
theorem symmetricPower_toMatrix_apply [Fintype I] [DecidableEq I]
    (b : Basis I k V) (ρ : Representation k G V) (n : ℕ)
    (g : G) (i j : {d : I →₀ ℕ // d.degree = n}) :
    LinearMap.toMatrix (symmetricPowerBasis k I n) (symmetricPowerBasis k I n)
        (symmetricPower b ρ n g) i j =
      (j.1.prod fun a e =>
        (∑ d : I, C (LinearMap.toMatrix b b (ρ g) d a) * X d) ^ e).coeff i.1 := by
  rw [LinearMap.toMatrix_apply, symmetricPowerBasis_repr]
  change (symmetricSubstitution b (ρ g) (symmetricPowerBasis k I n j).1).coeff i.1 = _
  rw [symmetricPowerBasis_apply, monomial_eq]
  simp only [map_one, one_mul]
  apply congrArg (fun p : MvPolynomial I k => p.coeff i.1)
  simp only [Finsupp.prod, map_prod, map_pow, symmetricSubstitution_X, Basis.constr_apply_fintype,
    Basis.equivFun_apply, smul_eq_C_mul, LinearMap.toMatrix_apply]

end SymmetricPower

section Induction

universe u v w

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G}
variable {V : Type (max u v w)} [AddCommGroup V] [Module k V]
variable {C : Type*}

/-- The index of the right coset of an element in a given enumeration of the cosets. -/
def rightCosetIndex (e : Quotient (QuotientGroup.rightRel S) ≃ C) (g : G) : C :=
  e (Quotient.mk'' g)

/-- The subgroup factor of an element relative to the representative of its right coset. -/
def rightCosetFactor (e : Quotient (QuotientGroup.rightRel S) ≃ C)
    (r : C → G) (hr : ∀ i, Quotient.mk'' (r i) = e.symm i) (g : G) : S :=
  ⟨g * (r (rightCosetIndex e g))⁻¹, QuotientGroup.rightRel_apply.mp
    (Quotient.exact (by
      change Quotient.mk'' (r (rightCosetIndex e g)) = Quotient.mk'' g
      exact (hr _).trans (e.symm_apply_apply _)))⟩

/-- Multiplying the subgroup factor by its right coset representative recovers the element. -/
theorem rightCosetFactor_mul_repr (e : Quotient (QuotientGroup.rightRel S) ≃ C)
    (r : C → G) (hr : ∀ i, Quotient.mk'' (r i) = e.symm i) (g : G) :
    (rightCosetFactor e r hr g : G) * r (rightCosetIndex e g) = g :=
  inv_mul_cancel_right _ _

variable (e : Quotient (QuotientGroup.rightRel S) ≃ C)
variable (r : C → G) (hr : ∀ i, Quotient.mk'' (r i) = e.symm i)

include hr in
private theorem rightCosetIndex_repr (i : C) : rightCosetIndex e (r i) = i := by
  rw [rightCosetIndex, hr, Equiv.apply_symm_apply]

private theorem rightCosetFactor_repr (i : C) : rightCosetFactor e r hr (r i) = 1 := by
  apply Subtype.ext
  change r i * (r (rightCosetIndex e (r i)))⁻¹ = 1
  rw [rightCosetIndex_repr e r hr i, mul_inv_cancel]

private theorem rightCosetIndex_mul (s : S) (g : G) :
    rightCosetIndex e ((s : G) * g) = rightCosetIndex e g :=
  congrArg e (Quotient.sound ⟨s, rfl⟩)

private theorem rightCosetFactor_mul (s : S) (g : G) :
    rightCosetFactor e r hr ((s : G) * g) = s * rightCosetFactor e r hr g := by
  apply Subtype.ext
  change (s : G) * g * (r (rightCosetIndex e ((s : G) * g)))⁻¹ =
    (s : G) * (g * (r (rightCosetIndex e g))⁻¹)
  rw [rightCosetIndex_mul, mul_assoc]

variable (ρ : Representation k S V)

private theorem coind_eval (f : Representation.coindV S.subtype ρ) (g : G) :
    ρ (rightCosetFactor e r hr g) (f.1 (r (rightCosetIndex e g))) = f.1 g := by
  rw [← f.2 (rightCosetFactor e r hr g) (r (rightCosetIndex e g))]
  exact congrArg f.1 (rightCosetFactor_mul_repr e r hr g)

private def coindCoordinates : Representation.coindV S.subtype ρ ≃ₗ[k] (C → V) where
  toFun f i := f.1 (r i)
  invFun x := ⟨fun g => ρ (rightCosetFactor e r hr g) (x (rightCosetIndex e g)),
    fun s g => by
      change ρ (rightCosetFactor e r hr ((s : G) * g)) (x (rightCosetIndex e ((s : G) * g))) = _
      rw [rightCosetFactor_mul, rightCosetIndex_mul, map_mul, Module.End.mul_apply]⟩
  left_inv f := Subtype.ext (funext (coind_eval e r hr ρ f))
  right_inv x := funext fun i => by
    change ρ (rightCosetFactor e r hr (r i)) (x (rightCosetIndex e (r i))) = x i
    rw [rightCosetFactor_repr, rightCosetIndex_repr e r hr i, map_one, Module.End.one_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [S.FiniteIndex]

private noncomputable def indCoindEquiv :
    (ρ.ind S.subtype).Equiv (ρ.coind S.subtype) := by
  classical
  exact Representation.equivOfIso (Rep.indCoindIso.{max v w, u, v} (S := S) (Rep.of ρ))

/-- The induced module has one copy of the subgroup module for each right coset. -/
noncomputable def inducedCoordinates :
    Representation.IndV S.subtype ρ ≃ₗ[k] (C → V) :=
  (indCoindEquiv ρ).toLinearEquiv.trans (coindCoordinates e r hr ρ)

/-- The action in induced coordinates uses the coset of the representative times the group element. -/
theorem inducedCoordinates_action (g : G) (x : Representation.IndV S.subtype ρ) (i : C) :
    inducedCoordinates e r hr ρ (ρ.ind S.subtype g x) i =
      ρ (rightCosetFactor e r hr (r i * g))
        (inducedCoordinates e r hr ρ x (rightCosetIndex e (r i * g))) := by
  let φ := indCoindEquiv ρ
  have h := LinearMap.congr_fun (φ.isIntertwining' g) x
  change φ (ρ.ind S.subtype g x) = ρ.coind S.subtype g (φ x) at h
  change (φ (ρ.ind S.subtype g x)).1 (r i) = _
  rw [h]
  change (φ x).1 (r i * g) =
    ρ (rightCosetFactor e r hr (r i * g)) ((φ x).1 (r (rightCosetIndex e (r i * g))))
  exact (coind_eval e r hr ρ (φ x) (r i * g)).symm

variable [Fintype C] {I : Type*}

/-- The coset basis is ordered by right coset first and input basis vector second. -/
noncomputable def inducedBasis (b : Basis I k V) :
    Basis (C × I) k (Representation.IndV S.subtype ρ) :=
  ((DFinsupp.basis (fun _ : C => b)).map
    (DFinsupp.linearEquivFunOnFintype.trans (inducedCoordinates e r hr ρ).symm)).reindex
    (Equiv.sigmaEquivProd C I)

/-- A coset basis coordinate is the corresponding coordinate in the subgroup module. -/
theorem inducedBasis_repr (b : Basis I k V) (x : Representation.IndV S.subtype ρ) (i : C × I) :
    (inducedBasis e r hr ρ b).repr x i =
      b.repr (inducedCoordinates e r hr ρ x i.1) i.2 := by
  rw [inducedBasis, Basis.repr_reindex_apply]
  rfl

variable [DecidableEq C]

private theorem inducedCoordinates_inducedBasis (b : Basis I k V) (i : C) (j : C × I) :
    inducedCoordinates e r hr ρ (inducedBasis e r hr ρ b j) i =
      if i = j.1 then b j.2 else 0 := by
  classical
  apply b.repr.injective
  ext a
  rw [← inducedBasis_repr e r hr ρ b (inducedBasis e r hr ρ b j) (i, a), Basis.repr_self]
  rcases j with ⟨j, d⟩
  by_cases h : i = j
  · subst i
    simp [Finsupp.single_apply]
  · simp [Prod.ext_iff, h]

/-- Each coset block of the induced matrix is the action of the associated subgroup factor. -/
theorem induced_toMatrix_apply [Fintype I] [DecidableEq I] (b : Basis I k V) (g : G)
    (i j : C × I) :
    LinearMap.toMatrix (inducedBasis e r hr ρ b) (inducedBasis e r hr ρ b)
        (ρ.ind S.subtype g) i j =
      if rightCosetIndex e (r i.1 * g) = j.1 then
        LinearMap.toMatrix b b (ρ (rightCosetFactor e r hr (r i.1 * g))) i.2 j.2
      else 0 := by
  rw [LinearMap.toMatrix_apply, inducedBasis_repr, inducedCoordinates_action,
    inducedCoordinates_inducedBasis]
  split_ifs <;> simp [LinearMap.toMatrix_apply]

end Induction

section FrobeniusReciprocity

universe u v w

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G}
variable {V W : Type (max u v w)} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : Representation k S V) (σ : Representation k G W)

/-- Intertwiners from an induced representation correspond to intertwiners into the restriction. -/
noncomputable def frobeniusReciprocity :
    ((ρ.ind S.subtype).IntertwiningMap σ) ≃ₗ[k] (ρ.IntertwiningMap (σ.comp S.subtype)) :=
  (Rep.homLinearEquiv (Rep.ind S.subtype (Rep.of ρ)) (Rep.of σ)).symm.trans
    ((Rep.indResHomEquiv S.subtype (Rep.of ρ) (Rep.of σ)).trans
      (Rep.homLinearEquiv (Rep.of ρ) (Rep.res S.subtype (Rep.of σ))))

/-- Frobenius reciprocity evaluates an intertwiner on the copy indexed by the identity. -/
theorem frobeniusReciprocity_apply (f : (ρ.ind S.subtype).IntertwiningMap σ) (x : V) :
    frobeniusReciprocity ρ σ f x = f (Representation.IndV.mk S.subtype ρ 1 x) := rfl

end FrobeniusReciprocity

namespace MatrixRep

/-- Reindexing a basis by its enumeration preserves the corresponding matrix entries. -/
theorem ofRepresentation_reindex_apply {k G V I : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [Fintype I] [DecidableEq I] {d : ℕ}
    (b : Basis I k V) (e : I ≃ Fin d) (ρ : Representation k G V) (g : G) (i j : I) :
    ofRepresentation (b.reindex e) ρ g (e i) (e j) =
      LinearMap.toMatrix b b (ρ g) i j := by
  simp only [ofRepresentation_apply, LinearMap.toMatrix_apply, Basis.repr_reindex_apply,
    Basis.reindex_apply, Equiv.symm_apply_apply]

end MatrixRep

end OpenTanuki.RepresentationTheory
