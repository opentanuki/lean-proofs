import OpenTanuki.RepresentationTheory.Sl2Classify
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.DirectSum.Module

/-! Complementary Lie submodules give finite direct-sum decompositions of sl₂ modules
into the canonical highest-weight modules. -/

namespace OpenTanuki.RepresentationTheory

open scoped DirectSum

section DirectSum

variable {R L ι : Type*} [CommRing R] [LieRing L]
variable {A B : ι → Type*}
variable [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  [∀ i, LieRingModule L (A i)]
variable [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  [∀ i, LieRingModule L (B i)]

/-- Componentwise Lie module equivalences induce an equivalence on the direct sums. -/
noncomputable def directSumLieEquiv (equiv : ∀ i, A i ≃ₗ⁅R,L⁆ B i) :
    (⨁ i, A i) ≃ₗ⁅R,L⁆ ⨁ i, B i where
  __ := DFinsupp.mapRange.linearEquiv fun i => (equiv i).toLinearEquiv
  map_lie' := by
    intro x v
    ext i
    simp only [DirectSum.lie_module_bracket_apply]
    exact (equiv i).toLieModuleHom.map_lie x (v i)

@[simp] theorem directSumLieEquiv_apply (equiv : ∀ i, A i ≃ₗ⁅R,L⁆ B i)
    (v : ⨁ i, A i) (i : ι) : directSumLieEquiv equiv v i = equiv i (v i) := by
  change (DFinsupp.mapRange.linearEquiv (fun j => (equiv j).toLinearEquiv) v) i = _
  simp

/-- Reindexing a direct sum along an equivalence preserves the Lie module structure. -/
noncomputable def directSumLieEquivCongrLeft {κ : Type*} (e : ι ≃ κ) :
    (⨁ i, A i) ≃ₗ⁅R,L⁆ ⨁ j, A (e.symm j) where
  __ := DirectSum.lequivCongrLeft R e
  map_lie' := by
    intro x v
    ext j
    change DirectSum.lequivCongrLeft R e ⁅x, v⁆ j =
      ⁅x, DirectSum.lequivCongrLeft R e v⁆ j
    simp only [DirectSum.lequivCongrLeft_apply, DirectSum.lie_module_bracket_apply]

@[simp] theorem directSumLieEquivCongrLeft_apply {κ : Type*} (e : ι ≃ κ)
    (v : ⨁ i, A i) (j : κ) :
    directSumLieEquivCongrLeft (R := R) (L := L) (A := A) e v j = v (e.symm j) :=
  DirectSum.lequivCongrLeft_apply R e v j

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- The sum of the inclusions of an internal direct sum of Lie submodules, as a Lie equivalence. -/
noncomputable def lieEquivOfIsInternal [DecidableEq ι] (N : ι → LieSubmodule R L M)
    (hN : DirectSum.IsInternal fun i => (N i).toSubmodule) :
    (⨁ i, N i) ≃ₗ⁅R,L⁆ M := by
  let A := fun i => (N i).toSubmodule
  let sumMap : (⨁ i, N i) →ₗ[R] M := DirectSum.coeLinearMap A
  refine { LinearEquiv.ofBijective sumMap hN with map_lie' := ?_ }
  intro x v
  change sumMap ⁅x, v⁆ = ⁅x, sumMap v⁆
  induction v using DirectSum.induction_on with
  | zero => simp
  | of i v =>
    let incl := DirectSum.lieModuleOf R ι L (fun i => ↥(N i)) i
    change sumMap ⁅x, incl v⁆ = ⁅x, sumMap (incl v)⁆
    have happly (v : N i) : sumMap (incl v) = (v : M) :=
      DirectSum.coeLinearMap_lof A i v
    rw [← incl.map_lie, happly, happly]
    rfl
  | add v w hv hw =>
    simp only [lie_add, map_add, hv, hw]

private theorem isIrreducible_of_isAtom {N : LieSubmodule R L M} (hN : IsAtom N) :
    LieModule.IsIrreducible R L N := by
  let _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot R L M).mpr hN.ne_bot
  apply LieModule.IsIrreducible.mk
  intro P hP
  apply (LieSubmodule.map_injective_of_injective N.injective_incl)
  rw [LieSubmodule.map_incl_top]
  exact ((hN.le_iff).mp LieSubmodule.map_incl_le).resolve_left fun h =>
    hP ((LieSubmodule.map_injective_of_injective N.injective_incl)
      (h.trans LieSubmodule.map_bot.symm))

end DirectSum

namespace Sl2

open LieAlgebra.SpecialLinear

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [LieRingModule (sl (Fin 2) K) M] [LieModule K (sl (Fin 2) K) M] [FiniteDimensional K M]

/-- A finite-dimensional sl₂ module whose Lie submodules all have complements decomposes
as a finite direct sum of the canonical highest-weight modules. -/
theorem exists_highestWeightDecomposition
    (hcompl : ∀ N : LieSubmodule K (sl (Fin 2) K) M, ∃ P, IsCompl N P) :
    ∃ (n : ℕ) (weights : Fin n → ℕ),
      Nonempty (M ≃ₗ⁅K,sl (Fin 2) K⁆ ⨁ i : Fin n, V K (weights i)) := by
  classical
  let atoms := {N : LieSubmodule K (sl (Fin 2) K) M | IsAtom N}
  have hspan : sSup atoms = ⊤ := by
    obtain ⟨P, hP⟩ := hcompl (sSup atoms)
    obtain rfl | ⟨N, hN, hle⟩ := eq_bot_or_exists_atom_le P
    · simpa using hP.sup_eq_top
    · have hbot : N ≤ ⊥ := by
        rw [← hP.inf_eq_bot]
        exact le_inf (le_sSup (show N ∈ atoms from hN)) hle
      exact (hN.ne_bot (le_bot_iff.mp hbot)).elim
  obtain ⟨s, hindep, hsup, hatom⟩ := exists_sSupIndep_of_sSup_atoms_eq_top hspan
  let _ : Finite s := (WellFoundedGT.finite_of_sSupIndep hindep).to_subtype
  let e := (Finite.equivFin s).symm
  let N : Fin (Nat.card s) → LieSubmodule K (sl (Fin 2) K) M := fun i => (e i).val
  have hindepN : iSupIndep N := ((sSupIndep_iff s).mp hindep).comp e.injective
  have hsupN : iSup N = ⊤ := by
    rw [← hsup, sSup_eq_iSup']
    exact e.iSup_congr fun _ => rfl
  have hN : DirectSum.IsInternal fun i => (N i).toSubmodule :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr hindepN)
      (by rw [← LieSubmodule.iSup_toSubmodule, hsupN, LieSubmodule.top_toSubmodule])
  have hclass (i : Fin (Nat.card s)) :
      ∃ w : ℕ, Nonempty (V K w ≃ₗ⁅K,sl (Fin 2) K⁆ N i) := by
    let _ : LieModule.IsIrreducible K (sl (Fin 2) K) (N i) :=
      isIrreducible_of_isAtom (hatom (e i).property)
    exact (existsUnique_equiv_highestWeight (K := K) (M := N i)).exists
  choose weights equiv using hclass
  exact ⟨_, weights, ⟨(lieEquivOfIsInternal N hN).symm.trans
    (directSumLieEquiv fun i => (equiv i).some.symm)⟩⟩

end Sl2

end OpenTanuki.RepresentationTheory
