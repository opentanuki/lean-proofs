import OpenTanuki.GroupTheory.GroupAlgebra
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A family of simple ideals, one for each isotypic component of the regular module,
gives one matrix representation in each irreducible isomorphism class. -/

namespace OpenTanuki.RepresentationTheory

open GroupTheory Module

variable {K G : Type*} [Field K] [Group G]

private noncomputable def ofModuleEquiv (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    (Representation.ofModule (k := K) (G := G) M).asModule ≃ₗ[MonoidAlgebra K G] M where
  toAddEquiv := ((Representation.ofModule (k := K) (G := G) M).asModuleEquiv).toAddEquiv.trans
    (RestrictScalars.addEquiv K (MonoidAlgebra K G) M)
  map_smul' a x := Representation.smul_ofModule_asModule M a x

private theorem finite_restrictScalars_ideal [Fintype G] (I : Ideal (MonoidAlgebra K G)) :
    Module.Finite K (RestrictScalars K (MonoidAlgebra K G) I) := by
  let A := MonoidAlgebra K G
  let e := RestrictScalars.addEquiv K A I
  let f : RestrictScalars K A I →ₗ[K] A :=
    { toFun := fun x => (e x).val
      map_add' := fun x y => congrArg Subtype.val (map_add e x y)
      map_smul' := fun c x => by
        change (e (c • x)).val = c • (e x).val
        rw [RestrictScalars.addEquiv_map_smul]
        exact (algebraMap_smul A c (e x).val) }
  exact Module.Finite.of_injective f (Subtype.val_injective.comp e.injective)

/-- A representation equivalence induces an equivalence of group-algebra modules. -/
noncomputable def equivAsModule {V W : Type*} [AddCommGroup V] [mv : Module K V]
    [AddCommGroup W] [Module K W] {p : Representation K G V} {q : Representation K G W}
    (e : p.Equiv q) : p.asModule ≃ₗ[MonoidAlgebra K G] q.asModule :=
  LinearEquiv.ofBijective ((Representation.IntertwiningMap.equivLinearMapAsModule p q)
    e.toIntertwiningMap) (EquivLike.bijective e)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
private theorem exists_matrixModel [Fintype G] (I : Ideal (MonoidAlgebra K G)) :
    ∃ (d : ℕ) (p : MatrixRep K G d),
      Nonempty (p.toRepresentation.asModule ≃ₗ[MonoidAlgebra K G] I) := by
  let m : Module K (RestrictScalars K (MonoidAlgebra K G) I) :=
    RestrictScalars.module K (MonoidAlgebra K G) I
  let _ : Module.Free K (RestrictScalars K (MonoidAlgebra K G) I) :=
    @Module.Free.of_divisionRing K (RestrictScalars K (MonoidAlgebra K G) I) _ _ m
  let _ : Module.Finite K (RestrictScalars K (MonoidAlgebra K G) I) :=
    finite_restrictScalars_ideal I
  let b := Module.finBasis K (RestrictScalars K (MonoidAlgebra K G) I)
  refine ⟨_, MatrixRep.ofRepresentation b (Representation.ofModule (k := K) (G := G) I), ⟨?_⟩⟩
  have e := equivAsModule (K := K) (G := G) (mv := m)
    (MatrixRep.basisEquiv b (Representation.ofModule (k := K) (G := G) I))
  exact e.symm.trans (ofModuleEquiv I)

/-- Over a field in which the group order is invertible there is a complete matrix family. -/
theorem exists_completeMatrixFamily [Fintype G] [NeZero (Nat.card G : K)] :
    ∃ (l : ℕ) (d : Fin l → ℕ) (ρ : (i : Fin l) → MatrixRep K G (d i)),
      IsCompleteMatrixFamily d ρ := by
  classical
  let _ : IsNoetherianRing (MonoidAlgebra K G) := IsNoetherianRing.of_finite K _
  let C := isotypicComponents (MonoidAlgebra K G) (MonoidAlgebra K G)
  let e := Finite.equivFin C
  let S (i : Fin (Nat.card C)) : Ideal (MonoidAlgebra K G) := (e.symm i).property.choose
  have hs (i : Fin (Nat.card C)) :
      IsSimpleModule (MonoidAlgebra K G) (S i) ∧
        (e.symm i).val = isotypicComponent (MonoidAlgebra K G) (MonoidAlgebra K G) (S i) :=
    (e.symm i).property.choose_spec
  let _ (i : Fin (Nat.card C)) : IsSimpleModule (MonoidAlgebra K G) (S i) := (hs i).1
  have hmodels (i : Fin (Nat.card C)) := exists_matrixModel (S i)
  choose d ρ hE using hmodels
  let E (i : Fin (Nat.card C)) := (hE i).some
  refine ⟨_, d, ρ, ⟨fun i => (E i).isSimpleModule_iff.mpr (hs i).1, ?_, ?_⟩⟩
  · intro i j hij
    refine ⟨fun f => hij (e.symm.injective (Subtype.ext ?_))⟩
    rw [(hs i).2, (hs j).2]
    exact ((E i).symm.trans (f.trans (E j))).isotypicComponent_eq
  · intro I hI
    let c : C := ⟨isotypicComponent (MonoidAlgebra K G) (MonoidAlgebra K G) I, ⟨I, hI, rfl⟩⟩
    let i := e c
    have hle : I ≤ isotypicComponent (MonoidAlgebra K G) (MonoidAlgebra K G) (S i) := by
      rw [← (hs i).2]
      change I ≤ (e.symm (e c)).val
      rw [Equiv.symm_apply_apply]
      exact I.le_isotypicComponent
    let _ := hI
    obtain ⟨u⟩ := isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent (MonoidAlgebra K G) (MonoidAlgebra K G) (S i)) I hle
    exact ⟨i, ⟨u.trans (E i).symm⟩⟩

end OpenTanuki.RepresentationTheory
