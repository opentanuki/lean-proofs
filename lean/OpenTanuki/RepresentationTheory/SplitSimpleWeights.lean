import OpenTanuki.RepresentationTheory.Weights
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! Highest-weight vectors in simple coroot coordinates and the target statements for
highest-weight classification and the Weyl character formula. -/

namespace OpenTanuki.RepresentationTheory

open scoped BigOperators Matrix

section HighestWeightVector

variable {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] {l : ℕ}

/-- A highest-weight vector is a nonzero joint coroot eigenvector annihilated by
every simple positive root vector. -/
def IsHighestWeightVector (h e : Fin l → L) (μ : Fin l → ℤ) (v : V) : Prop :=
  v ≠ 0 ∧ v ∈ integralWeightSpace (K := K) h μ ∧ ∀ i, ⁅e i, v⁆ = 0

/-- Checking the simple positive root vectors suffices to check the Lie algebra they generate. -/
theorem isHighestWeightVector_iff_lieSpan (h e : Fin l → L) (μ : Fin l → ℤ) (v : V) :
    IsHighestWeightVector (K := K) h e μ v ↔
      v ≠ 0 ∧ v ∈ integralWeightSpace (K := K) h μ ∧
        ∀ x ∈ LieSubalgebra.lieSpan K L (Set.range e), ⁅x, v⁆ = 0 := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro he x hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact he i
    | zero => simp
    | add x y _ _ hx hy => simp [add_lie, hx, hy]
    | smul c x _ hx => simp [smul_lie, hx]
    | lie x y _ _ hx hy => simp [lie_lie, hx, hy]
  · exact fun hv i => hv _ (LieSubalgebra.subset_lieSpan (Set.mem_range_self i))

end HighestWeightVector

namespace SplitSimple

open LieAlgebra.IsKilling
open LieModule Module

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} {l : ℕ} (b : LieAlgebra.Basis (Fin l) H)

/-- A highest weight of a finite-dimensional module is dominant, by applying the sl₂
primitive-vector theorem to each simple coroot. -/
theorem highestWeight_dominant {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V] {μ : Fin l → ℤ} {v : V}
    (hv : IsHighestWeightVector (K := K) b.h b.e μ v) : IsDominantWeight μ := by
  intro i
  have hp : (b.sl2 i).HasPrimitiveVectorWith v (μ i : K) :=
    ⟨hv.1, (mem_integralWeightSpace (K := K) b.h μ v).mp hv.2.1 i, hv.2.2 i⟩
  obtain ⟨n, hn⟩ := hp.exists_nat
  have hn' : (n : ℤ) = μ i := Int.cast_injective (α := K) (by simpa only [Int.cast_natCast] using hn.symm)
  rw [← hn']
  exact Int.natCast_nonneg n

/-- Target for highest-weight classification of finite-dimensional irreducibles, in matrix
coordinates. A dominant integral weight has a representative, each irreducible has a unique
highest weight, and an irreducible is equivalent to the representative of that weight. -/
def HighestWeightClassification : Prop :=
  let DominantWeight := {μ : Fin l → ℤ // IsDominantWeight μ}
  ∃ (d : DominantWeight → ℕ) (ρ : ∀ μ, LieMatrixRep K L (d μ)),
    (∀ μ : DominantWeight,
      letI := (ρ μ).toLieRingModule
      letI := (ρ μ).toLieModule
      LieModule.IsIrreducible K L (Fin (d μ) → K) ∧
        ∃ v : Fin (d μ) → K, IsHighestWeightVector (K := K) b.h b.e μ.val v) ∧
    ∀ (n : ℕ) (σ : LieMatrixRep K L n),
      letI := σ.toLieRingModule
      letI := σ.toLieModule
      LieModule.IsIrreducible K L (Fin n → K) →
        (∃! μ : Fin l → ℤ, ∃ v : Fin n → K, IsHighestWeightVector (K := K) b.h b.e μ v) ∧
        ∀ μ : DominantWeight, (∃ v : Fin n → K, IsHighestWeightVector (K := K) b.h b.e μ.val v) →
          letI := (ρ μ).toLieRingModule
          Nonempty ((Fin n → K) ≃ₗ⁅K,L⁆ (Fin (d μ) → K))

section Weyl

variable [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [H.IsCartanSubalgebra] [IsTriangularizable K H L]

local notation "Φ" => rootSystem H

omit [H.IsCartanSubalgebra] in
/-- The Cartan row giving a simple root is its pairing with the ordered simple coroots. -/
theorem simpleRootWeight_eq_base (i j : Fin l) :
    simpleRootWeight b.A i j = b.base.cartanMatrix (b.baseSupportEquiv i) (b.baseSupportEquiv j) := by
  rw [b.cartanMatrix_base_eq]
  simp [simpleRootWeight, Matrix.reindex_apply]

private noncomputable def corootLatticeBasis : Basis (Fin l) ℤ ((Φ).corootSpan ℤ) :=
  b.base.flip.toWeightBasisInt.reindex b.baseSupportEquiv.symm

private theorem coe_corootLatticeBasis (j : Fin l) :
    (corootLatticeBasis b j : H) = b.h' j := by
  let ordering : Fin l ≃ b.base.flip.support := b.baseSupportEquiv
  have he : corootLatticeBasis b j = b.base.flip.toWeightBasisInt (ordering j) :=
    Basis.reindex_apply b.base.flip.toWeightBasisInt ordering.symm j
  exact (congrArg Subtype.val he).trans
    ((b.base.flip.coe_toWeightBasisInt_apply (ordering j)).trans (b.coroot_eq_h' j))

/-- The matrix on integral weights in simple coroot coordinates. Its i-th row is the
simple coroot expansion of the inverse image of the i-th simple coroot. -/
noncomputable def weylWeightMatrix (w : (Φ).weylGroup) : Matrix (Fin l) (Fin l) ℤ :=
  fun i j => (corootLatticeBasis b).repr
    ((Φ).corootSpanMem ℤ (w.val.indexEquiv.symm (b.baseSupportEquiv i))) j

/-- The integral coordinate matrix agrees with Mathlib's linear Weyl action on the Cartan dual. -/
theorem weylWeightMatrix_apply (w : (Φ).weylGroup) (μ : Dual K H) (i : Fin l) :
    w.val.weightEquiv μ (b.h' i) = ∑ j, (weylWeightMatrix b w i j : K) * μ (b.h' j) := by
  rw [← b.coroot_eq_h' i]
  change (Φ).toLinearMap (w.val.weightEquiv μ) ((Φ).coroot (b.baseSupportEquiv i)) = _
  rw [RootPairing.Equiv.toLinearMap_weightEquiv]
  change μ (w.val.coweightEquiv ((Φ).coroot (b.baseSupportEquiv i))) = _
  rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply]
  let μZ := (μ.restrictScalars ℤ).comp ((Φ).corootSpan ℤ).subtype
  have heq := congrArg μZ ((corootLatticeBasis b).sum_repr
    ((Φ).corootSpanMem ℤ (w.val.indexEquiv.symm (b.baseSupportEquiv i))))
  rw [map_sum] at heq
  simpa only [μZ, weylWeightMatrix, map_smul, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Submodule.subtype_apply, coe_corootLatticeBasis,
    ← Int.cast_smul_eq_zsmul K, smul_eq_mul, rootSystem_coroot_apply] using heq.symm

private instance : Finite (Φ).weylGroup := by
  apply Finite.of_injective (fun w : (Φ).weylGroup => w.val.indexEquiv)
  intro x y h
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective Φ
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := Φ)) ?_
  intro i
  change x.val.weightMap ((Φ).root i) = y.val.weightMap ((Φ).root i)
  rw [RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply]
  exact congrArg (fun e : Equiv.Perm H.root => (Φ).root (e i)) h

/-- The Weyl alternant in the integral group algebra of the weight lattice. -/
noncomputable def weylAlternant (ν : Fin l → ℤ) : AddMonoidAlgebra ℤ (Fin l → ℤ) :=
  letI := Fintype.ofFinite (Φ).weylGroup
  ∑ w : (Φ).weylGroup,
    AddMonoidAlgebra.single (weylWeightMatrix b w *ᵥ ν) (weylWeightMatrix b w).det

/-- The cross-multiplied Weyl character identity. The Weyl vector has every simple coroot
coordinate equal to one. -/
def WeylCharacterIdentity (μ : Fin l → ℤ) (c : FormalCharacter l) : Prop :=
  AddMonoidAlgebra.mapRingHom _ (Nat.castRingHom ℤ) c.laurent *
      weylAlternant b (fun _ => 1) = weylAlternant b (μ + fun _ => 1)

/-- Target for the Weyl character formula on finite-dimensional irreducible modules. -/
def WeylCharacterFormula : Prop :=
  ∀ (n : ℕ) (ρ : LieMatrixRep K L n),
    letI := ρ.toLieRingModule
    letI := ρ.toLieModule
    LieModule.IsIrreducible K L (Fin n → K) →
      ∀ μ : Fin l → ℤ, (∃ v : Fin n → K, IsHighestWeightVector (K := K) b.h b.e μ v) →
        ∃ a : IntegralWeightBasis (K := K) (V := Fin n → K) b.h (Fin n),
          WeylCharacterIdentity b μ a.character

end Weyl

end SplitSimple

end OpenTanuki.RepresentationTheory
