import MatrixAlgebras.R017773.PartialRegular
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
/-!
A generic projection avoids three kinds of exceptional subspaces.
These come from test supports, singular images, and eigenspaces.
-/
namespace MatrixAlgebras.R017773.Rect.Model
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence
set_option Elab.async false
noncomputable section
variable {K ι T : Type*} [Field K] [Fintype ι]
variable [AddCommGroup T] [Module K T]
variable (P : Model K ι T 3)

def V (i : P.active) : Module.End K (Vec 3 K) where
  toFun x b := P.β i.val (vecMulVec x (Pi.single b 1))
  map_add' x y := by funext b; simp [add_vecMulVec]
  map_smul' t x := by funext b; simp [smul_vecMulVec]

def On (I : Finset ↥P.active) (C : T) : Prop :=
  ∀ i : P.active, i ∉ I → P.γ i.val C = 0

def space (I : Finset ↥P.active) : Submodule K (Vec 2 K) where
  carrier := {x | ∀ u : Vec 2 K, (∀ C, P.On I C → u ᵥ* P.test C = 0) → u ⬝ᵥ x = 0}
  zero_mem' u _ := dotProduct_zero u
  add_mem' hx hy u hu := by rw [dotProduct_add,hx u hu,hy u hu,add_zero]
  smul_mem' t _ hx u hu := by rw [dotProduct_smul,hx u hu,smul_zero]

lemma space_mem (I : Finset ↥P.active) {C : T} (h : P.On I C)
    {a : Vec 2 K} {s : Vec 3 K} (ns : s ≠ 0)
    (eq : P.test C = vecMulVec a s) : a ∈ P.space I := by
  intro u hu
  have e := hu C h
  rw [eq,vecMul_vecMulVec,smul_eq_zero] at e
  exact e.resolve_right ns

structure Good (Q : P.Projection) (L : Eqn K) : Prop where
  held : ∀ I i, Q.p i ∈ P.space I → ∀ z, P.U i.val *ᵥ z ∈ P.space I
  stable : ∀ i, normal L (Q.p i) = 0 → ∀ z, normal L (P.U i.val *ᵥ z) = 0
  onto : ∀ i, Q.v ∈ (P.V i).range → Function.Surjective (P.V i)
  fixed : ∀ i j x, P.V j x = Q.v → P.V i x ∈ K ∙ Q.v → ∀ y, P.V i y ∈ K ∙ P.V j y

private lemma generic [Infinite K] {J : Type*} [Finite J] (f : J → Submodule K (Vec 3 K)) :
    ∃ v, ∀ i, v ∈ f i → f i = ⊤ := by
  classical
  let S := {i // f i ≠ ⊤}
  obtain ⟨v,h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : S => f i.val) fun i => i.property
  exact ⟨v,fun i hi => by_contra fun he => h ⟨i,he⟩ hi⟩

theorem choose [Infinite K] (L : Eqn K) : ∃ Q : P.Projection, P.Good Q L := by
  classical
  let J := {i : P.active // (P.V i).range = ⊤}
  choose R hR using fun j : J => (P.V j.val).exists_rightInverse_of_surjective j.property
  let A (i : P.active) (j : J) : Module.End K (Vec 3 K) := (P.V i).comp (R j)
  let W := Σ i : P.active, Σ j : J, (A i j).Eigenvalues
  let f : Option (↥P.active ⊕ Finset ↥P.active × ↥P.active ⊕ ↥P.active ⊕ ↥P.active ⊕ W) →
      Submodule K (Vec 3 K)
    | none => ⊥
    | some (.inl i) => (P.U i.val).mulVecLin.ker
    | some (.inr (.inl (I,i))) => (P.space I).comap (P.U i.val).mulVecLin
    | some (.inr (.inr (.inl i))) => ((normal L).comp (P.U i.val).mulVecLin).ker
    | some (.inr (.inr (.inr (.inl i)))) => (P.V i).range
    | some (.inr (.inr (.inr (.inr ⟨i,j,c⟩)))) => (A i j).eigenspace c.val
  obtain ⟨v,h⟩ := generic f
  have nv : v ≠ 0 := fun e => bot_ne_top (h none (by rw [e]; exact Submodule.zero_mem _))
  have onto (i) (hi : v ∈ (P.V i).range) : (P.V i).range = ⊤ :=
    h (some (.inr (.inr (.inr (.inl i))))) hi
  let l (i : P.active) : Vec 2 K →ₗ[K] K := {
    toFun u := u ⬝ᵥ (P.U i.val *ᵥ v)
    map_add' u w := add_dotProduct _ _ _
    map_smul' t u := smul_dotProduct _ _ _ }
  have hh (i) : (l i).ker ≠ ⊤ := by
    intro he
    have eq : (P.U i.val).mulVecLin.ker = ⊤ := h (some (.inl i)) (by
      change P.U i.val *ᵥ v = 0
      funext a
      have hz : Pi.single a (1 : K) ⬝ᵥ (P.U i.val *ᵥ v) = 0 :=
        show Pi.single a 1 ∈ (l i).ker by rw [he]; exact Submodule.mem_top
      simpa using hz)
    apply (P.active_iff i.val).mp i.property
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec]
    exact show Pi.single j 1 ∈ (P.U i.val).mulVecLin.ker by rw [eq]; exact Submodule.mem_top
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => (l i).ker) hh
  refine ⟨⟨v,u,nv,hu⟩,?_,?_,fun i hi => LinearMap.range_eq_top.mp (onto i hi),?_⟩
  · intro I i hi z
    have eq : (P.space I).comap (P.U i.val).mulVecLin = ⊤ :=
      h (some (.inr (.inl (I,i)))) hi
    exact show z ∈ (P.space I).comap (P.U i.val).mulVecLin by rw [eq]; exact Submodule.mem_top
  · intro i hi z
    have eq : ((normal L).comp (P.U i.val).mulVecLin).ker = ⊤ :=
      h (some (.inr (.inr (.inl i)))) hi
    exact show z ∈ ((normal L).comp (P.U i.val).mulVecLin).ker by rw [eq]; exact Submodule.mem_top
  · intro i j x hx hi y
    let j' : J := ⟨j,onto j ⟨x,hx⟩⟩
    have inj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp j'.property)
    have rv (z) : R j' (P.V j z) = z :=
      inj (LinearMap.congr_fun (hR j') (P.V j z))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hi
    have ev : v ∈ (A i j').eigenspace c := by
      apply Module.End.mem_eigenspace_iff.mpr
      change P.V i (R j' v) = c • v
      change P.V j x = v at hx
      rw [← hx,rv,hx]
      exact hc.symm
    have e : (A i j').eigenspace c = ⊤ :=
      h (some (.inr (.inr (.inr (.inr ⟨i,j',c,
        Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨ev,nv⟩)⟩))))) ev
    have q := Module.End.mem_eigenspace_iff.mp
      (show P.V j y ∈ (A i j').eigenspace c by rw [e]; exact Submodule.mem_top)
    change P.V i (R j' (P.V j y)) = c • P.V j y at q
    rw [rv] at q
    exact Submodule.mem_span_singleton.mpr ⟨c,q.symm⟩

end
end MatrixAlgebras.R017773.Rect.Model

