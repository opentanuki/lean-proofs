import OpenTanuki.Bilinear
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.ValuationFrame
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Lie.OfAssociative

/-! Equivariant bilinear and trilinear maps of representations. A nonzero equivariant bilinear
map between irreducible group representations gives a concise tensor in any bases. -/

namespace OpenTanuki.RepresentationTheory

open Module
open scoped Matrix TensorProduct

section Monoid

variable {R G V W U Z : Type*} [CommSemiring R] [Monoid G]
  [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid U] [AddCommMonoid Z]
  [Module R V] [Module R W] [Module R U] [Module R Z]

/-- A bilinear map commuting with the diagonal action on its two inputs. -/
structure EquivariantBilin (ρ : Representation R G V) (σ : Representation R G W)
    (τ : Representation R G U) extends V →ₗ[R] W →ₗ[R] U where
  equivariant (g : G) (v : V) (w : W) :
    toLinearMap (ρ g v) (σ g w) = τ g (toLinearMap v w)

/-- A trilinear map commuting with the diagonal action on its three inputs. -/
structure EquivariantTrilin (ρ : Representation R G V) (σ : Representation R G W)
    (τ : Representation R G U) (π : Representation R G Z) extends V →ₗ[R] W →ₗ[R] U →ₗ[R] Z where
  equivariant (g : G) (v : V) (w : W) (u : U) :
    toLinearMap (ρ g v) (σ g w) (τ g u) = π g (toLinearMap v w u)

namespace EquivariantBilin

variable {ρ : Representation R G V} {σ : Representation R G W} {τ : Representation R G U}

/-- Exchanging the two inputs preserves equivariance. -/
def flip (f : EquivariantBilin ρ σ τ) : EquivariantBilin σ ρ τ :=
  { f.toLinearMap.flip with equivariant := fun g w v => f.equivariant g v w }

/-- The linearization of an equivariant bilinear map is an intertwiner. -/
noncomputable def lift (f : EquivariantBilin ρ σ τ) :
    Representation.IntertwiningMap (ρ.tprod σ) τ :=
  (TensorProduct.lift f.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ fun g x => by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, f.equivariant]
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem lift_tmul (f : EquivariantBilin ρ σ τ) (v : V) (w : W) :
    f.lift (v ⊗ₜ w) = f.toLinearMap v w :=
  TensorProduct.lift.tmul v w

end EquivariantBilin

end Monoid

namespace EquivariantBilin

section Group

variable {R G V W U : Type*} [CommSemiring R] [Group G]
  [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid U] [Module R V] [Module R W] [Module R U]
  {ρ : Representation R G V} {σ : Representation R G W} {τ : Representation R G U}

/-- Currying in the first argument intertwines the action on the first factor and the
contragredient action on the space of linear maps. -/
def toIntertwiningMap (f : EquivariantBilin ρ σ τ) :
    Representation.IntertwiningMap ρ (Representation.linHom σ τ) :=
  f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun g v =>
    LinearMap.ext fun w => by
      simp only [Representation.linHom_apply, LinearMap.comp_apply]
      rw [← f.equivariant g v (σ g⁻¹ w), σ.self_inv_apply]

end Group

section Field

variable {K G V W U : Type*} [Field K] [Group G]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup U] [Module K V] [Module K W] [Module K U]
  {ρ : Representation K G V} {σ : Representation K G W} {τ : Representation K G U}

/-- A nonzero equivariant bilinear map out of an irreducible first factor has injective currying. -/
theorem injective_toLinearMap [Representation.IsIrreducible ρ] (f : EquivariantBilin ρ σ τ)
    (h : f.toLinearMap ≠ 0) : Function.Injective f.toLinearMap :=
  (Representation.IsIrreducible.injective_or_eq_zero f.toIntertwiningMap).resolve_right fun he =>
    h (congrArg Representation.IntertwiningMap.toLinearMap he)

/-- A nonzero equivariant bilinear map to an irreducible representation has surjective
linearization. -/
theorem surjective_lift [Representation.IsIrreducible τ] (f : EquivariantBilin ρ σ τ)
    (h : f.toLinearMap ≠ 0) : Function.Surjective f.lift :=
  (Representation.IsIrreducible.surjective_or_eq_zero f.lift).resolve_right fun he => h <| by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    have hw := congrArg (fun x : Representation.IntertwiningMap (ρ.tprod σ) τ => x (v ⊗ₜ w)) he
    simpa only [lift_tmul, Representation.IntertwiningMap.coe_zero, Pi.zero_apply,
      LinearMap.zero_apply] using hw

variable {m n k : ℕ}

private theorem rank_flatFirst_eq (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W)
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

private theorem rank_flatThird_eq (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W)
    (bU : Basis (Fin k) K U) (f : V →ₗ[K] W →ₗ[K] U)
    (hf : Function.Surjective (TensorProduct.lift f)) :
    (bilinearTensor bV bW bU f).flatThird.rank = k := by
  let b := bV.tensorProduct bW
  have hm : (bilinearTensor bV bW bU f).flatThird = LinearMap.toMatrix b bU (TensorProduct.lift f) := by
    ext o j
    rw [LinearMap.toMatrix_apply, show b j = bV j.1 ⊗ₜ[K] bW j.2 from Basis.tensorProduct_apply' _ _ _,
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

/-- A nonzero equivariant bilinear map between irreducible group representations uses
the full dimension of all three factors in any bases. -/
theorem isConcise [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    [Representation.IsIrreducible τ] (f : EquivariantBilin ρ σ τ) (hf : f.toLinearMap ≠ 0)
    (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W) (bU : Basis (Fin k) K U) :
    IsConcise (bilinearTensor bV bW bU f.toLinearMap) := by
  have hf' : f.flip.toLinearMap ≠ 0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact congrArg (fun x : W →ₗ[K] V →ₗ[K] U => x w v) he
  refine ⟨rank_flatFirst_eq bV bW bU _ (f.injective_toLinearMap hf), ?_,
    rank_flatThird_eq bV bW bU _ (f.surjective_lift hf)⟩
  let flipped := (bilinearTensor bW bV bU f.flip.toLinearMap).flatFirst
  have hsecond :
      (bilinearTensor bV bW bU f.toLinearMap).flatSecond =
        Matrix.reindex (Equiv.refl _) (Equiv.prodComm _ _) flipped := by
    ext j p
    rfl
  rw [hsecond, Matrix.rank_reindex]
  exact rank_flatFirst_eq bW bV bU _ (f.flip.injective_toLinearMap hf')

private theorem rank_le_borderRank_of_natural {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : NaturalFlattening m n k ι κ 1) (T : Tensor m n k K) :
    (F.toFun T).rank ≤ borderRank T := by
  obtain ⟨rows, cols, h⟩ := exists_det_submatrix_ne_zero_of_le_rank (F.toFun T) le_rfl
  simpa only [one_mul] using F.le_borderRank_of_det_ne_zero T rows cols h

/-- The border rank of a nonzero equivariant bilinear map between irreducibles is at least
the largest of the three dimensions. -/
theorem le_borderRank [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    [Representation.IsIrreducible τ] (f : EquivariantBilin ρ σ τ) (hf : f.toLinearMap ≠ 0)
    (bV : Basis (Fin m) K V) (bW : Basis (Fin n) K W) (bU : Basis (Fin k) K U) :
    max m (max n k) ≤ borderRank (bilinearTensor bV bW bU f.toLinearMap) := by
  let T := bilinearTensor bV bW bU f.toLinearMap
  obtain ⟨hm, hn, hk⟩ := f.isConcise hf bV bW bU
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

end Field

end EquivariantBilin

section Multiplication

variable {R A G H : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Monoid G] [Monoid H]

/-- The product monoid acts by multiplication on the left and by inverse multiplication on the right. -/
def leftRightRepresentation (u : G →* Aˣ) (v : H →* Aˣ) : Representation R (G × H) A where
  toFun g := (LinearMap.mul R A (u g.1 : A)).comp ((LinearMap.mul R A).flip ((v g.2)⁻¹ : Aˣ))
  map_one' := LinearMap.ext fun x => by
    change (u 1 : A) * (x * ((v 1)⁻¹ : Aˣ)) = x
    simp
  map_mul' g h := LinearMap.ext fun x => by
    change (u (g.1 * h.1) : A) * (x * ((v (g.2 * h.2))⁻¹ : Aˣ)) =
      (u g.1 : A) * (((u h.1 : A) * (x * ((v h.2)⁻¹ : Aˣ))) * ((v g.2)⁻¹ : Aˣ))
    simp only [map_mul, mul_inv_rev, Units.val_mul, mul_assoc]

@[simp] theorem leftRightRepresentation_apply (u : G →* Aˣ) (v : H →* Aˣ) (g : G × H) (x : A) :
    leftRightRepresentation (R := R) u v g x = (u g.1 : A) * (x * ((v g.2)⁻¹ : Aˣ)) := rfl

/-- Multiplication intertwines the separate actions on the two inputs with their combined action. -/
def multiplicationEquivariant (u : G →* Aˣ) (v : H →* Aˣ) :
    EquivariantBilin (leftRightRepresentation (R := R) u (1 : H →* Aˣ))
      (leftRightRepresentation (1 : G →* Aˣ) v) (leftRightRepresentation u v) :=
  { LinearMap.mul R A with
    equivariant := fun g x y => by
      simp only [leftRightRepresentation_apply, MonoidHom.one_apply, inv_one, Units.val_one,
        mul_one, one_mul, LinearMap.mul_apply', mul_assoc] }

end Multiplication

/-- Group algebra multiplication is equivariant for the left and right regular group actions. -/
noncomputable def groupAlgebraMultiplicationEquivariant (R G : Type*) [CommRing R] [Group G] :=
  multiplicationEquivariant (R := R)
    (MonoidAlgebra.of R G).toHomUnits (MonoidAlgebra.of R G).toHomUnits

attribute [local instance] LieRing.ofAssociativeRing in
/-- The Lie bracket is equivariant under an action by Lie algebra automorphisms. -/
def lieBracketEquivariant {R G L : Type*} [CommRing R] [Monoid G] [LieRing L] [LieAlgebra R L]
    (ρ : Representation R G L) (a : G → L ≃ₗ⁅R⁆ L)
    (h : ∀ g, ρ g = (a g).toLinearEquiv.toLinearMap) : EquivariantBilin ρ ρ ρ :=
  { (LieAlgebra.ad R L).toLinearMap with
    equivariant := fun g x y => by
      change ⁅ρ g x, ρ g y⁆ = ρ g ⁅x, y⁆
      rw [h]
      exact ((a g).map_lie x y).symm }

end OpenTanuki.RepresentationTheory
