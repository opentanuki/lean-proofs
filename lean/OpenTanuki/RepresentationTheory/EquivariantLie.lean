import OpenTanuki.Bilinear
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.ValuationFrame
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Equivariant bilinear maps of Lie modules, as Lie module homomorphisms out of the tensor
product. A bilinear map whose two curryings are injective and whose linearization is surjective
has a concise coordinate tensor, so its border rank is at least each of the three dimensions.
A nonzero equivariant bilinear map between irreducible Lie modules over a field has this
property. -/

namespace OpenTanuki.RepresentationTheory

open Module
open scoped Matrix TensorProduct

section Concise

variable {K V W U : Type*} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module K V] [Module K W] [Module K U] {m n k : ℕ}

private theorem rank_flatFirst_eq_of_injective (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W)
    (bU : Basis (Fin k) K U) (f : V →ₗ[K] W →ₗ[K] U) (hf : Function.Injective f) :
    (bilinearTensor bV bW bU f).flatFirst.rank = m := by
  let T := bilinearTensor bV bW bU f
  have hcoord (x : Fin m → K) (j : Fin n) (o : Fin k) :
      (x ᵥ* T.flatFirst) (j, o) = bU.repr (f (bV.equivFun.symm x) (bW j)) o := by
    rw [Basis.equivFun_symm_apply]
    simp only [Matrix.vecMul, dotProduct, Tensor.flatFirst, T, bilinearTensor,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hinj : Function.Injective T.flatFirst.vecMul := by
    intro x y hxy
    apply bV.equivFun.symm.injective
    apply hf
    apply bW.ext
    intro j
    apply bU.repr.injective
    ext o
    exact (hcoord x j o).symm.trans ((congrFun hxy (j, o)).trans (hcoord y j o))
  simpa only [Fintype.card_fin] using (Matrix.vecMul_injective_iff.mp hinj).rank_matrix

private theorem rank_flatThird_eq_of_surjective (bV : Basis (Fin m) K V)
    (bW : Basis (Fin n) K W) (bU : Basis (Fin k) K U) (f : V →ₗ[K] W →ₗ[K] U)
    (hf : Function.Surjective (TensorProduct.lift f)) :
    (bilinearTensor bV bW bU f).flatThird.rank = k := by
  let b := bV.tensorProduct bW
  have hm : (bilinearTensor bV bW bU f).flatThird =
      LinearMap.toMatrix b bU (TensorProduct.lift f) := by
    ext o j
    rw [LinearMap.toMatrix_apply,
      show b j = bV j.1 ⊗ₜ[K] bW j.2 from Basis.tensorProduct_apply' _ _ _,
      TensorProduct.lift.tmul]
    rfl
  rw [hm]
  suffices hsurj : Function.Surjective (LinearMap.toMatrix b bU (TensorProduct.lift f)).mulVec by
    simpa only [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  intro y
  obtain ⟨x, hx⟩ := hf (bU.equivFun.symm y)
  refine ⟨b.equivFun x, ?_⟩
  have h := LinearMap.toMatrix_mulVec_repr b bU (TensorProduct.lift f) x
  change (LinearMap.toMatrix b bU (TensorProduct.lift f)) *ᵥ (b.equivFun x) =
    bU.equivFun (TensorProduct.lift f x) at h
  rw [h, hx, LinearEquiv.apply_symm_apply]

/-- A bilinear map whose curryings in both arguments are injective and whose linearization is
surjective has a concise coordinate tensor in any bases. -/
theorem isConcise_bilinearTensor (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W)
    (bU : Basis (Fin k) K U) (f : V →ₗ[K] W →ₗ[K] U) (h₁ : Function.Injective f)
    (h₂ : Function.Injective f.flip) (h₃ : Function.Surjective (TensorProduct.lift f)) :
    IsConcise (bilinearTensor bV bW bU f) := by
  refine ⟨rank_flatFirst_eq_of_injective bV bW bU f h₁, ?_,
    rank_flatThird_eq_of_surjective bV bW bU f h₃⟩
  have hsecond : (bilinearTensor bV bW bU f).flatSecond =
      Matrix.reindex (Equiv.refl _) (Equiv.prodComm _ _)
        (bilinearTensor bW bV bU f.flip).flatFirst := by
    ext j p
    rfl
  rw [hsecond, Matrix.rank_reindex]
  exact rank_flatFirst_eq_of_injective bW bV bU f.flip h₂

private theorem rank_le_borderRank_of_natural {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : NaturalFlattening m n k ι κ 1) (T : Tensor m n k K) :
    (F.toFun T).rank ≤ borderRank T := by
  obtain ⟨rows, cols, h⟩ := exists_det_submatrix_ne_zero_of_le_rank (F.toFun T) le_rfl
  simpa only [one_mul] using F.le_borderRank_of_det_ne_zero T rows cols h

/-- The border rank of a concise tensor is at least the largest of its three dimensions. -/
theorem IsConcise.le_borderRank {T : Tensor m n k K} (hT : IsConcise T) :
    max m (max n k) ≤ borderRank T := by
  obtain ⟨hm, hn, hk⟩ := hT
  have h₁ : T.flatFirst.rank ≤ borderRank T :=
    rank_le_borderRank_of_natural NaturalFlattening.flatFirst T
  have h₂ : T.flatSecond.rank ≤ borderRank T :=
    rank_le_borderRank_of_natural NaturalFlattening.flatSecond T
  have h₃ : T.flatThird.rank ≤ borderRank T :=
    rank_le_borderRank_of_natural NaturalFlattening.flatThird T
  change T.flatFirst.rank = m at hm
  change T.flatSecond.rank = n at hn
  change T.flatThird.rank = k at hk
  rw [hm] at h₁
  rw [hn] at h₂
  rw [hk] at h₃
  exact max_le h₁ (max_le h₂ h₃)

end Concise

namespace LieEquivariant

variable {K L V W U : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
  [AddCommGroup U] [Module K U] [LieRingModule L U]

/-- The vectors of the first factor that pair to zero with every vector of the second factor
form a Lie submodule. -/
def leftKernel (φ : V ⊗[K] W →ₗ⁅K,L⁆ U) : LieSubmodule K L V where
  carrier := {v | ∀ w, φ (v ⊗ₜ w) = 0}
  add_mem' {a b} ha hb w := by rw [TensorProduct.add_tmul, map_add, ha w, hb w, add_zero]
  zero_mem' w := by rw [TensorProduct.zero_tmul, map_zero]
  smul_mem' c a ha w := by rw [← TensorProduct.smul_tmul', map_smul, ha w, smul_zero]
  lie_mem {x a} ha w := by
    have h := φ.map_lie x (a ⊗ₜ w)
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, ha w, lie_zero] at h
    have hw : φ (a ⊗ₜ ⁅x, w⁆) = 0 := ha ⁅x, w⁆
    rw [hw, add_zero] at h
    exact h

/-- The vectors of the second factor that pair to zero with every vector of the first factor
form a Lie submodule. -/
def rightKernel (φ : V ⊗[K] W →ₗ⁅K,L⁆ U) : LieSubmodule K L W where
  carrier := {w | ∀ v, φ (v ⊗ₜ w) = 0}
  add_mem' {a b} ha hb v := by rw [TensorProduct.tmul_add, map_add, ha v, hb v, add_zero]
  zero_mem' v := by rw [TensorProduct.tmul_zero, map_zero]
  smul_mem' c a ha v := by rw [TensorProduct.tmul_smul, map_smul, ha v, smul_zero]
  lie_mem {x a} ha v := by
    have h := φ.map_lie x (v ⊗ₜ a)
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, ha v, lie_zero] at h
    have hv : φ (⁅x, v⁆ ⊗ₜ a) = 0 := ha ⁅x, v⁆
    rw [hv, zero_add] at h
    exact h

private theorem ne_top_leftKernel {φ : V ⊗[K] W →ₗ⁅K,L⁆ U} (hφ : φ ≠ 0) : leftKernel φ ≠ ⊤ := by
  intro htop
  apply hφ
  apply LieModuleHom.coe_injective
  have hl : (φ : V ⊗[K] W →ₗ[K] U) = 0 := TensorProduct.ext' fun v w => by
    have hv : v ∈ leftKernel φ := htop ▸ LieSubmodule.mem_top v
    exact hv w
  funext x
  exact LinearMap.congr_fun hl x

private theorem ne_top_rightKernel {φ : V ⊗[K] W →ₗ⁅K,L⁆ U} (hφ : φ ≠ 0) :
    rightKernel φ ≠ ⊤ := by
  intro htop
  apply hφ
  apply LieModuleHom.coe_injective
  have hl : (φ : V ⊗[K] W →ₗ[K] U) = 0 := TensorProduct.ext' fun v w => by
    have hw : w ∈ rightKernel φ := htop ▸ LieSubmodule.mem_top w
    exact hw v
  funext x
  exact LinearMap.congr_fun hl x

/-- A nonzero equivariant bilinear map out of an irreducible first factor has injective currying
in the first argument. -/
theorem injective_curry [LieModule.IsIrreducible K L V] {φ : V ⊗[K] W →ₗ⁅K,L⁆ U} (hφ : φ ≠ 0) :
    Function.Injective (TensorProduct.curry (φ : V ⊗[K] W →ₗ[K] U)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hbot : leftKernel φ = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top (leftKernel φ)).resolve_right (ne_top_leftKernel hφ)
  have hmem : v ∈ leftKernel φ := fun w => by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w
    simpa only [TensorProduct.curry_apply, LinearMap.zero_apply, LieModuleHom.coe_toLinearMap] using h
  rw [hbot] at hmem
  exact (LieSubmodule.mem_bot v).mp hmem

/-- A nonzero equivariant bilinear map out of an irreducible second factor has injective currying
in the second argument. -/
theorem injective_curry_flip [LieModule.IsIrreducible K L W] {φ : V ⊗[K] W →ₗ⁅K,L⁆ U}
    (hφ : φ ≠ 0) :
    Function.Injective (TensorProduct.curry (φ : V ⊗[K] W →ₗ[K] U)).flip := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have hbot : rightKernel φ = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top (rightKernel φ)).resolve_right (ne_top_rightKernel hφ)
  have hmem : w ∈ rightKernel φ := fun v => by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hw) v
    simpa only [LinearMap.flip_apply, TensorProduct.curry_apply, LinearMap.zero_apply,
      LieModuleHom.coe_toLinearMap] using h
  rw [hbot] at hmem
  exact (LieSubmodule.mem_bot w).mp hmem

/-- A nonzero equivariant map onto an irreducible Lie module is surjective. -/
theorem surjective [LieModule.IsIrreducible K L U] {φ : V ⊗[K] W →ₗ⁅K,L⁆ U} (hφ : φ ≠ 0) :
    Function.Surjective φ := by
  have hr : φ.range = ⊤ := by
    apply (IsSimpleOrder.eq_bot_or_eq_top φ.range).resolve_left
    intro hbot
    apply hφ
    ext x
    have hx : φ x ∈ φ.range := φ.mem_range_self x
    rw [hbot] at hx
    exact (LieSubmodule.mem_bot _).mp hx
  exact (LieModuleHom.range_eq_top φ).mp hr

variable {m n k : ℕ}

/-- The coordinate tensor of a nonzero equivariant bilinear map between irreducible Lie modules
is concise in any bases. -/
theorem isConcise [LieModule.IsIrreducible K L V] [LieModule.IsIrreducible K L W]
    [LieModule.IsIrreducible K L U] {φ : V ⊗[K] W →ₗ⁅K,L⁆ U} (hφ : φ ≠ 0)
    (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W) (bU : Basis (Fin k) K U) :
    IsConcise (bilinearTensor bV bW bU (TensorProduct.curry (φ : V ⊗[K] W →ₗ[K] U))) := by
  refine isConcise_bilinearTensor bV bW bU _ (injective_curry hφ) (injective_curry_flip hφ) ?_
  have hlift : TensorProduct.lift (TensorProduct.curry (φ : V ⊗[K] W →ₗ[K] U)) =
      (φ : V ⊗[K] W →ₗ[K] U) :=
    (TensorProduct.lift.unique fun v w => TensorProduct.curry_apply _ v w).symm
  rw [hlift]
  exact surjective hφ

/-- The border rank of a nonzero equivariant bilinear map between irreducible Lie modules is at
least the largest of the three dimensions. -/
theorem le_borderRank [LieModule.IsIrreducible K L V] [LieModule.IsIrreducible K L W]
    [LieModule.IsIrreducible K L U] {φ : V ⊗[K] W →ₗ⁅K,L⁆ U} (hφ : φ ≠ 0)
    (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W) (bU : Basis (Fin k) K U) :
    max m (max n k) ≤
      borderRank (bilinearTensor bV bW bU (TensorProduct.curry (φ : V ⊗[K] W →ₗ[K] U))) :=
  IsConcise.le_borderRank (isConcise hφ bV bW bU)

end LieEquivariant

end OpenTanuki.RepresentationTheory
