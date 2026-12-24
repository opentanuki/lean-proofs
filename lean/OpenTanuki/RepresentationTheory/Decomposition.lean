import OpenTanuki.RepresentationTheory.Matrix
import OpenTanuki.LinearAlgebra.InverseCertificate
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.DirectSum.Module
import OpenTanuki.GroupTheory.GroupAlgebra

/-! A representation decomposition certificate verifies a change to the matrices of a chosen
target representation by checking the generators. The block-diagonal target `⊕_i ρ_i^{m_i}` lists
the summands in a fixed order, each repeated by its multiplicity, and an accepted certificate with
this target is an equivalence with Mathlib's direct sum of the copies. Simple constituents are
counted by intertwiner dimensions over an algebraically closed coefficient field. -/

namespace OpenTanuki.RepresentationTheory

open scoped Matrix

/-- A proposed equivalence to the matrices of a target representation. -/
structure RepDecompositionCert (R : Type*) (m n : ℕ) where
  linear : MatrixInverseCert R m n

namespace RepDecompositionCert

variable {R : Type*} [CommSemiring R] {m n : ℕ} (c : RepDecompositionCert R m n)
variable {G : Type*} [Monoid G] (ρ : MatrixRep R G m) (σ : MatrixRep R G n)

/-- Check the inverse and the intertwining equation on the specified generators. -/
def check [DecidableEq R] (gens : List G) : Bool :=
  c.linear.check && gens.all fun g =>
    decide (c.linear.forward * ρ g = σ g * c.linear.forward)

private theorem check_iff [DecidableEq R] (gens : List G) :
    c.check ρ σ gens = true ↔ c.linear.check = true ∧
      ∀ g ∈ gens, c.linear.forward * ρ g = σ g * c.linear.forward := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- A certificate whose matrices are inverse and intertwine on the generators is accepted. -/
theorem check_eq_true_of [DecidableEq R] {gens : List G}
    (h1 : c.linear.forward * c.linear.inverse = 1) (h2 : c.linear.inverse * c.linear.forward = 1)
    (h3 : ∀ g ∈ gens, c.linear.forward * ρ g = σ g * c.linear.forward) : c.check ρ σ gens = true :=
  (c.check_iff ρ σ gens).mpr ⟨c.linear.check_iff.mpr ⟨h1, h2⟩, h3⟩

private def intertwiningSubmonoid : Submonoid G where
  carrier := {g | c.linear.forward * ρ g = σ g * c.linear.forward}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change c.linear.forward * ρ g = σ g * c.linear.forward at hg
    change c.linear.forward * ρ h = σ h * c.linear.forward at hh
    change c.linear.forward * ρ (g * h) = σ (g * h) * c.linear.forward
    rw [map_mul, map_mul, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hh, Matrix.mul_assoc]

private noncomputable def equivOfIntertwining [DecidableEq R]
    (hi : c.linear.check = true) (h : ∀ g, g ∈ c.intertwiningSubmonoid ρ σ) :
    ρ.toRepresentation.Equiv σ.toRepresentation :=
  Representation.Equiv.mk (c.linear.linearEquiv hi) fun g =>
    LinearMap.ext fun v => by
      change c.linear.forward *ᵥ (ρ g *ᵥ v) = σ g *ᵥ (c.linear.forward *ᵥ v)
      have hg : c.linear.forward * ρ g = σ g * c.linear.forward := h g
      simp only [Matrix.mulVec_mulVec, hg]

/-- Matrices checked on monoid generators give an equivalence of the representations. -/
noncomputable def soundMonoid [DecidableEq R] (gens : List G)
    (hg : Submonoid.closure {g | g ∈ gens} = ⊤) (h : c.check ρ σ gens = true) :
    ρ.toRepresentation.Equiv σ.toRepresentation :=
  c.equivOfIntertwining ρ σ ((c.check_iff ρ σ gens).mp h).1 fun g =>
    have hle : Submonoid.closure {x | x ∈ gens} ≤ c.intertwiningSubmonoid ρ σ :=
      (Submonoid.closure_le).mpr
      ((c.check_iff ρ σ gens).mp h).2
    hle (by rw [hg]; trivial)

end RepDecompositionCert

namespace RepDecompositionCert

variable {R G : Type*} [CommSemiring R] [Group G] {m n : ℕ} (c : RepDecompositionCert R m n)
  (ρ : MatrixRep R G m) (σ : MatrixRep R G n)

private def intertwiningSubgroup : Subgroup G :=
  { c.intertwiningSubmonoid ρ σ with
    inv_mem' := fun {g} hg => by
      let P := c.linear.forward
      change P * ρ g = σ g * P at hg
      change P * ρ g⁻¹ = σ g⁻¹ * P
      calc
        P * ρ g⁻¹ = (σ g⁻¹ * σ g) * P * ρ g⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one,
          Matrix.one_mul]
        _ = σ g⁻¹ * (σ g * P) * ρ g⁻¹ := by simp only [Matrix.mul_assoc]
        _ = σ g⁻¹ * (P * ρ g) * ρ g⁻¹ := by rw [hg]
        _ = σ g⁻¹ * P := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] }

/-- Matrices checked on group generators give an equivalence of the representations. -/
noncomputable def soundGroup [DecidableEq R] (gens : List G)
    (hg : Subgroup.closure {g | g ∈ gens} = ⊤) (h : c.check ρ σ gens = true) :
    ρ.toRepresentation.Equiv σ.toRepresentation :=
  c.equivOfIntertwining ρ σ ((c.check_iff ρ σ gens).mp h).1 fun g =>
    have hle : Subgroup.closure {x | x ∈ gens} ≤ c.intertwiningSubgroup ρ σ :=
      (Subgroup.closure_le (c.intertwiningSubgroup ρ σ)).mpr
      ((c.check_iff ρ σ gens).mp h).2
    hle (by rw [hg]; trivial)

omit ρ σ in
/-- A checked coordinate change intertwines the original representations in the supplied bases. -/
noncomputable def soundWithBases [DecidableEq R]
    {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (p : Representation R G V) (q : Representation R G W)
    (bV : Module.Basis (Fin m) R V) (bW : Module.Basis (Fin n) R W)
    (gens : List G) (hg : Subgroup.closure {g | g ∈ gens} = ⊤)
    (h : c.check (MatrixRep.ofRepresentation bV p) (MatrixRep.ofRepresentation bW q) gens = true) :
    p.Equiv q :=
  (MatrixRep.basisEquiv bV p).trans
    ((c.soundGroup _ _ gens hg h).trans (MatrixRep.basisEquiv bW q).symm)

end RepDecompositionCert

section BlockSum

open scoped DirectSum

variable {R G : Type*} [CommSemiring R] [Monoid G] {k : ℕ}

/-- The position of the coordinate `a` of the copy `c` of the summand `i` in the block order:
summands in increasing order, the copies of each summand consecutive, and the coordinates of each
copy consecutive. -/
def blockSumIndex (d m : Fin k → ℕ) :
    (Σ p : (Σ i, Fin (m i)), Fin (d p.1)) ≃ Fin (∑ i, m i * d i) :=
  (Equiv.sigmaAssoc fun i (_ : Fin (m i)) => Fin (d i)).trans
    ((Equiv.sigmaCongrRight fun i =>
      (Equiv.sigmaEquivProd (Fin (m i)) (Fin (d i))).trans finProdFinEquiv).trans
      (GroupTheory.blockIndex k fun i => m i * d i))

/-- The block-diagonal matrix representation `⊕_i ρ_i^{m_i}` in the block order of
`blockSumIndex`. -/
def MatrixRep.blockSum (d m : Fin k → ℕ) (ρ : (i : Fin k) → MatrixRep R G (d i)) :
    MatrixRep R G (∑ i, m i * d i) :=
  (Matrix.reindexAlgEquiv R R (blockSumIndex d m)).toRingEquiv.toRingHom.toMonoidHom.comp
    ((Matrix.blockDiagonal'RingHom (fun p : (Σ i, Fin (m i)) => Fin (d p.1)) R).toMonoidHom.comp
      (MonoidHom.pi fun p => ρ p.1))

theorem MatrixRep.blockSum_apply (d m : Fin k → ℕ) (ρ : (i : Fin k) → MatrixRep R G (d i))
    (g : G) : MatrixRep.blockSum d m ρ g =
      Matrix.reindex (blockSumIndex d m) (blockSumIndex d m)
        (Matrix.blockDiagonal' fun p => ρ p.1 g) := rfl

/-- The coordinates of the block order identify the block-diagonal representation with the direct
sum of the copies of the summands. -/
noncomputable def MatrixRep.blockSumEquiv (d m : Fin k → ℕ) (ρ : (i : Fin k) → MatrixRep R G (d i)) :
    (MatrixRep.blockSum d m ρ).toRepresentation.Equiv
      (Representation.directSum fun p : (Σ i, Fin (m i)) => (ρ p.1).toRepresentation) := by
  classical
  let L : (Fin (∑ i, m i * d i) → R) ≃ₗ[R] ⨁ p : (Σ i, Fin (m i)), (Fin (d p.1) → R) :=
    (LinearEquiv.funCongrLeft R R (blockSumIndex d m)).trans
      ((LinearEquiv.piCurry R fun (p : Σ i, Fin (m i)) (_ : Fin (d p.1)) => R).trans
      (DirectSum.linearEquivFunOnFintype R _ fun p : (Σ i, Fin (m i)) => Fin (d p.1) → R).symm)
  refine Representation.Equiv.mk L fun g => LinearMap.ext fun x => ?_
  apply (DirectSum.linearEquivFunOnFintype R _ fun p : (Σ i, Fin (m i)) => Fin (d p.1) → R).injective
  funext p a
  have hsymm (f : (p : Σ i, Fin (m i)) → Fin (d p.1) → R) (q : Σ i, Fin (m i)) :
      (DirectSum.linearEquivFunOnFintype R _ fun p : (Σ i, Fin (m i)) => Fin (d p.1) → R).symm f q =
        f q := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, L, LinearEquiv.trans_apply,
    DirectSum.linearEquivFunOnFintype_apply, Representation.directSum_apply, DirectSum.lmap_apply,
    LinearEquiv.piCurry_apply, LinearEquiv.funCongrLeft_apply, MatrixRep.toRepresentation_apply,
    hsymm, Sigma.curry, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct,
    MatrixRep.blockSum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (blockSumIndex d m), Fintype.sum_sigma, Finset.sum_eq_single p]
  · simp only [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]
  · intro q _ hq
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hq), zero_mul]
  · exact fun h => absurd (Finset.mem_univ p) h

end BlockSum

namespace RepDecompositionCert

open scoped DirectSum

variable {R G : Type*} [CommSemiring R] [Group G] {n k : ℕ}

/-- A certificate checked against the block-diagonal target `⊕_i σ_i^{m_i}` on group generators is
an equivalence with the direct sum of the copies of the summands. -/
noncomputable def soundBlockSum [DecidableEq R] (d m : Fin k → ℕ)
    (c : RepDecompositionCert R n (∑ i, m i * d i)) (ρ : MatrixRep R G n)
    (σ : (i : Fin k) → MatrixRep R G (d i)) (gens : List G)
    (hg : Subgroup.closure {g | g ∈ gens} = ⊤)
    (h : c.check ρ (MatrixRep.blockSum d m σ) gens = true) :
    ρ.toRepresentation.Equiv
      (Representation.directSum fun p : (Σ i, Fin (m i)) => (σ p.1).toRepresentation) :=
  (c.soundGroup ρ _ gens hg h).trans (MatrixRep.blockSumEquiv d m σ)

end RepDecompositionCert

section Multiplicity

variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Over a splitting field the multiplicity of an irreducible in a semisimple representation
is the dimension of the space of intertwiners from the irreducible. -/
noncomputable def multiplicity (σ : Representation K G W) (ρ : Representation K G V) : ℕ :=
  Module.finrank K (Representation.IntertwiningMap σ ρ)

/-- Over an algebraically closed field a finite-dimensional irreducible occurs once in itself. -/
theorem multiplicity_self [IsAlgClosed K] [FiniteDimensional K V] (ρ : Representation K G V)
    [Representation.IsIrreducible ρ] : multiplicity ρ ρ = 1 :=
  Representation.IsIrreducible.finrank_intertwiningMap_self ρ

/-- Distinct irreducibles have zero multiplicity in each other. -/
theorem multiplicity_eq_zero_of_isEmpty (ρ : Representation K G V) (σ : Representation K G W)
    [Representation.IsIrreducible σ] [Representation.IsIrreducible ρ] [IsEmpty (σ.Equiv ρ)] :
    multiplicity σ ρ = 0 :=
  Module.finrank_eq_zero_of_subsingleton _ _

end Multiplicity

section Isotypic

open scoped DirectSum

variable {K G V W : Type*} [Field K] [Group G] [Fintype G] [NeZero (Nat.card G : K)]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

local notation "A" => MonoidAlgebra K G

/-- A finite-dimensional representation is a finite internal sum of simple group-algebra modules. -/
theorem exists_simple_decomposition (ρ : Representation K G V) [FiniteDimensional K V] :
    ∃ (n : ℕ) (S : Fin n → Submodule A ρ.asModule),
      Nonempty (ρ.asModule ≃ₗ[A] ⨁ i, S i) ∧ ∀ i, IsSimpleModule A (S i) := by
  let _ : Module.Finite A ρ.asModule := Module.Finite.of_restrictScalars_finite K A _
  obtain ⟨n, S, e, h⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A ρ.asModule
  exact ⟨n, S, ⟨e⟩, h⟩

/-- The isotypic components are an internal direct sum in good characteristic. -/
theorem isInternal_isotypicComponents (ρ : Representation K G V) :
    DirectSum.IsInternal (fun c : isotypicComponents A ρ.asModule => c.val) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (sSupIndep_iff _).mp (sSupIndep_isotypicComponents A ρ.asModule)
  · rw [← sSup_eq_iSup']
    exact sSup_isotypicComponents A ρ.asModule

/-- The isotypic component of an irreducible is a finite sum of copies of that irreducible. -/
theorem exists_isotypicCopies (ρ : Representation K G V) (σ : Representation K G W)
    [FiniteDimensional K V] [Representation.IsIrreducible σ] :
    ∃ n : ℕ,
      Nonempty (isotypicComponent A ρ.asModule σ.asModule ≃ₗ[A] (Fin n → σ.asModule)) := by
  let _ : IsNoetherianRing A := IsNoetherianRing.of_finite K A
  let _ : Module.Finite A ρ.asModule := Module.Finite.of_restrictScalars_finite K A _
  exact (IsIsotypicOfType.isotypicComponent A ρ.asModule σ.asModule).linearEquiv_fun

omit [Fintype G] [NeZero (Nat.card G : K)] in
/-- The number of copies in an isotypic equivalence is the intertwiner multiplicity. -/
theorem multiplicity_eq_of_isotypicEquiv [IsAlgClosed K] [FiniteDimensional K W]
    (ρ : Representation K G V) (σ : Representation K G W) [Representation.IsIrreducible σ]
    {n : ℕ}
    (e : isotypicComponent A ρ.asModule σ.asModule ≃ₗ[A] (Fin n → σ.asModule)) :
    multiplicity σ ρ = n := by
  let N := isotypicComponent A ρ.asModule σ.asModule
  have hr (f : σ.asModule →ₗ[A] ρ.asModule) : LinearMap.range f ≤ N := by
    by_cases h : f = 0
    · rw [h, LinearMap.range_zero]
      exact bot_le
    · exact le_sSup ⟨(LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero h)).symm⟩
  let toComponent : (σ.asModule →ₗ[A] ρ.asModule) ≃ₗ[K] (σ.asModule →ₗ[A] N) :=
    { toFun := fun f => f.codRestrict N (fun x => hr f ⟨x, rfl⟩)
      invFun := fun f => N.subtype.comp f
      left_inv := fun f => LinearMap.ext fun _ => rfl
      right_inv := fun f => LinearMap.ext fun _ => Subtype.ext rfl
      map_add' := fun f g => LinearMap.ext fun _ => Subtype.ext rfl
      map_smul' := fun r f => LinearMap.ext fun _ => Subtype.ext rfl }
  let toCopies : (σ.asModule →ₗ[A] N) ≃ₗ[K] (σ.asModule →ₗ[A] (Fin n → σ.asModule)) :=
    { toFun := fun f => e.toLinearMap.comp f
      invFun := fun f => e.symm.toLinearMap.comp f
      left_inv := fun f => LinearMap.ext fun x => e.symm_apply_apply (f x)
      right_inv := fun f => LinearMap.ext fun x => e.apply_symm_apply (f x)
      map_add' := fun f g => LinearMap.ext fun x => e.map_add (f x) (g x)
      map_smul' := fun r f => LinearMap.ext fun x => (e.restrictScalars K).map_smul r (f x) }
  let product : (σ.asModule →ₗ[A] (Fin n → σ.asModule)) ≃ₗ[K] (Fin n → Module.End A σ.asModule) :=
    (LinearEquiv.linearMapPi K).symm
  let eEnd := LinearEquiv.ofBijective (Algebra.linearMap K (Module.End A σ.asModule))
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K)
  let _ : Module.Finite K (Module.End A σ.asModule) := Module.Finite.equiv eEnd
  have hEnd : Module.finrank K (Module.End A σ.asModule) = 1 := by
    exact eEnd.finrank_eq.symm.trans (CommSemiring.finrank_self K)
  unfold multiplicity
  rw [(Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).finrank_eq,
    toComponent.finrank_eq, toCopies.finrank_eq, product.finrank_eq, Module.finrank_pi_fintype]
  simp only [hEnd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin,
    mul_one, Nat.cast_id]

end Isotypic

end OpenTanuki.RepresentationTheory
