import OpenTanuki.RepresentationTheory.SO3
import OpenTanuki.RepresentationTheory.EquivariantLie
import Mathlib.Analysis.Complex.Basic
import OpenTanuki.Border.BaseChange

/-! Clebsch–Gordan tensors of SU(2) and SO(3).

For split sl₂ in characteristic zero, a Lie module map between highest-weight modules is zero
unless the highest weights agree, and two such maps are proportional; since the tensor product
`V(m) ⊗ V(n)` is the multiplicity-free sum of the `V(m + n - 2j)`, equivariant maps
`V(m) ⊗ V(n) → V(k)` form a space of dimension at most one, which is zero unless
`k = m + n - 2j` with `j ≤ min m n`. -/

namespace OpenTanuki.RepresentationTheory

open Module LieAlgebra.SpecialLinear LieAlgebra.Orthogonal
open scoped TensorProduct DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Sl2

variable {K : Type*} [Field K] [CharZero K]

/-- A vector of a highest-weight module killed by the raising operator is a multiple of the
highest weight vector. -/
theorem eq_smul_of_lie_e_eq_zero {n : ℕ} {w : V K n} (hw : ⁅e K, w⁆ = 0) :
    w = w 0 • dividedPowerBasis K n 0 := by
  rw [lie_apply, highestWeight_e] at hw
  rw [dividedPowerBasis_apply]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change w 0 = w 0 * (Pi.single 0 1 : Fin (n + 1) → K) 0
    simp
  · have hrow := raising_mulVec_apply K n w i.castSucc
    rw [dite_eq_left (show i.castSucc.val < n from i.isLt)] at hrow
    have hi : ((n : K) - i.val) * w i.succ = 0 := hrow.symm.trans (congrFun hw i.castSucc)
    have hn : (n : K) - i.val ≠ 0 := sub_ne_zero.mpr fun q =>
      (Nat.ne_of_gt i.isLt) (Nat.cast_injective (R := K) q)
    have hv := (mul_eq_zero.mp hi).resolve_left hn
    change w i.succ = w 0 * (Pi.single 0 1 : Fin (n + 1) → K) i.succ
    simp [hv]

private theorem map_highest_eq {a b : ℕ} (f : V K a →ₗ⁅K, sl (Fin 2) K⁆ V K b) :
    f (dividedPowerBasis K a 0) =
      f (dividedPowerBasis K a 0) 0 • dividedPowerBasis K b 0 := by
  apply eq_smul_of_lie_e_eq_zero
  rw [← LieModuleHom.map_lie, lie_e_basis_zero, map_zero]

private theorem map_highest_ne_zero {a b : ℕ} (f : V K a →ₗ⁅K, sl (Fin 2) K⁆ V K b)
    (hf : f ≠ 0) : f (dividedPowerBasis K a 0) ≠ 0 := by
  intro h0
  have _ := isIrreducible_highestWeight K a
  have hker : f.ker = ⊤ := by
    apply (IsSimpleOrder.eq_bot_or_eq_top f.ker).resolve_left
    intro hb
    have hmem : dividedPowerBasis K a 0 ∈ f.ker := LieModuleHom.mem_ker.mpr h0
    rw [hb, LieSubmodule.mem_bot] at hmem
    exact (dividedPowerBasis K a).ne_zero 0 hmem
  apply hf
  ext v
  have hv : v ∈ f.ker := hker ▸ LieSubmodule.mem_top v
  exact LieModuleHom.mem_ker.mp hv

/-- A nonzero Lie module map between highest-weight modules forces equal highest weights. -/
theorem eq_of_lieModuleHom_ne_zero {a b : ℕ} (f : V K a →ₗ⁅K, sl (Fin 2) K⁆ V K b)
    (hf : f ≠ 0) : a = b := by
  have h1 := map_highest_eq f
  have h2 : ⁅h K, f (dividedPowerBasis K a 0)⁆ = (a : K) • f (dividedPowerBasis K a 0) := by
    rw [← LieModuleHom.map_lie, lie_h_basis, map_smul, Fin.val_zero, Nat.cast_zero, mul_zero,
      sub_zero]
  rw [h1, lie_smul, lie_h_basis, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, smul_comm] at h2
  have hc : f (dividedPowerBasis K a 0) 0 ≠ 0 := by
    intro hz
    apply map_highest_ne_zero f hf
    rw [h1, hz, zero_smul]
  have h3 : ((b : K) - a) • (f (dividedPowerBasis K a 0) 0 • dividedPowerBasis K b 0) = 0 := by
    rw [sub_smul, h2, sub_self]
  rw [smul_smul] at h3
  have h4 := (smul_eq_zero.mp h3).resolve_right ((dividedPowerBasis K b).ne_zero 0)
  have h5 := (mul_eq_zero.mp h4).resolve_right hc
  exact (Nat.cast_injective (R := K) (sub_eq_zero.mp h5)).symm

/-- Two Lie module maps between highest-weight modules, the second nonzero, are proportional. -/
theorem lieModuleHom_eq_smul {a b : ℕ} (f g : V K a →ₗ⁅K, sl (Fin 2) K⁆ V K b) (hg : g ≠ 0) :
    ∃ c : K, f = c • g := by
  have e1 := map_highest_eq f
  have e2 := map_highest_eq g
  set v₀ := dividedPowerBasis K a 0
  set w₀ := dividedPowerBasis K b 0
  set cf := f v₀ 0
  set cg := g v₀ 0
  have hg0 : cg ≠ 0 := by
    intro hz
    apply map_highest_ne_zero g hg
    rw [e2, hz, zero_smul]
  refine ⟨cf / cg, ?_⟩
  by_contra hne
  apply map_highest_ne_zero (f - (cf / cg) • g) (sub_ne_zero.mpr hne)
  change f v₀ - (cf / cg) • g v₀ = 0
  calc f v₀ - (cf / cg) • g v₀ = cf • w₀ - (cf / cg) • (cg • w₀) := by rw [← e1, ← e2]
    _ = 0 := by rw [smul_smul, div_mul_cancel₀ _ hg0, sub_self]

end Sl2

section Equivariant

variable {K L M N P M' N' P' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
  [AddCommGroup P] [Module K P] [LieRingModule L P]
  [AddCommGroup M'] [Module K M'] [LieRingModule L M']
  [AddCommGroup N'] [Module K N'] [LieRingModule L N']
  [AddCommGroup P'] [Module K P'] [LieRingModule L P']

variable (L) in
/-- A bilinear map of Lie modules is equivariant if `f [x, m] n + f m [x, n] = [x, f m n]`. -/
def IsLieEquivariant (f : M →ₗ[K] N →ₗ[K] P) : Prop :=
  ∀ (x : L) (m : M) (n : N), f ⁅x, m⁆ n + f m ⁅x, n⁆ = ⁅x, f m n⁆

/-- An equivariant bilinear map as a Lie module map out of the tensor product. -/
noncomputable def IsLieEquivariant.toLieModuleHom {f : M →ₗ[K] N →ₗ[K] P}
    (hf : IsLieEquivariant L f) : M ⊗[K] N →ₗ⁅K,L⁆ P :=
  { TensorProduct.lift f with
    map_lie' := fun {x t} => by
      induction t using TensorProduct.inductionOn with
      | tmul m n =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.lift.tmul]
        exact hf x m n
      | add t u ht hu =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom] at ht hu ⊢
        rw [show ⁅x, t + u⁆ = ⁅x, t⁆ + ⁅x, u⁆ from lie_add x t u, map_add, ht, hu, map_add,
          lie_add] }

@[simp] theorem IsLieEquivariant.toLieModuleHom_tmul {f : M →ₗ[K] N →ₗ[K] P}
    (hf : IsLieEquivariant L f) (m : M) (n : N) : hf.toLieModuleHom (m ⊗ₜ n) = f m n :=
  TensorProduct.lift.tmul _ _

theorem IsLieEquivariant.toLieModuleHom_ne_zero {f : M →ₗ[K] N →ₗ[K] P}
    (hf : IsLieEquivariant L f) (h : f ≠ 0) : hf.toLieModuleHom ≠ 0 := by
  intro h0
  apply h
  ext m n
  have := congrArg (fun φ : M ⊗[K] N →ₗ⁅K,L⁆ P => φ (m ⊗ₜ n)) h0
  simpa using this

theorem isLieEquivariant_of_lieModuleHom (φ : M ⊗[K] N →ₗ⁅K,L⁆ P) :
    IsLieEquivariant L (TensorProduct.curry (φ : M ⊗[K] N →ₗ[K] P)) := by
  intro x m n
  simp only [TensorProduct.curry_apply, LieModuleHom.coe_toLinearMap, ← map_add,
    ← TensorProduct.LieModule.lie_tmul_right, LieModuleHom.map_lie]

omit [LieModule K L M] [LieModule K L N] in
theorem IsLieEquivariant.smul [LieModule K L P] {f : M →ₗ[K] N →ₗ[K] P} (hf : IsLieEquivariant L f) (c : K) :
    IsLieEquivariant L (c • f) := by
  intro x m n
  simp only [LinearMap.smul_apply, ← smul_add, hf x m n, lie_smul]

omit [LieAlgebra K L] [LieModule K L M] [LieModule K L N] in
/-- Equivariance is preserved by composing with Lie module equivalences on all three factors. -/
theorem IsLieEquivariant.compEquiv {f : M →ₗ[K] N →ₗ[K] P} (hf : IsLieEquivariant L f)
    (α : M' ≃ₗ⁅K,L⁆ M) (β : N' ≃ₗ⁅K,L⁆ N) (γ : P ≃ₗ⁅K,L⁆ P') :
    IsLieEquivariant L (((f.compl₁₂ (α : M' →ₗ[K] M) (β : N' →ₗ[K] N)).compr₂
      (γ : P →ₗ[K] P'))) := by
  intro x m n
  have hα : α ⁅x, m⁆ = ⁅x, α m⁆ := α.toLieModuleHom.map_lie x m
  have hβ : β ⁅x, n⁆ = ⁅x, β n⁆ := β.toLieModuleHom.map_lie x n
  have hγ : γ ⁅x, f (α m) (β n)⁆ = ⁅x, γ (f (α m) (β n))⁆ :=
    γ.toLieModuleHom.map_lie x _
  change γ (f (α ⁅x, m⁆) (β n)) + γ (f (α m) (β ⁅x, n⁆)) = ⁅x, γ (f (α m) (β n))⁆
  rw [hα, hβ, ← map_add, hf, hγ]

omit [LieAlgebra K L] [LieModule K L M] [LieModule K L N] in
theorem compEquiv_eq_zero_iff (f : M →ₗ[K] N →ₗ[K] P) (α : M' ≃ₗ⁅K,L⁆ M) (β : N' ≃ₗ⁅K,L⁆ N)
    (γ : P ≃ₗ⁅K,L⁆ P') :
    ((f.compl₁₂ (α : M' →ₗ[K] M) (β : N' →ₗ[K] N)).compr₂ (γ : P →ₗ[K] P')) = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext u v
    have := LinearMap.congr_fun₂ h (α.symm u) (β.symm v)
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.zero_apply] at this
    change γ (f (α (α.symm u)) (β (β.symm v))) = 0 at this
    rw [LieModuleEquiv.apply_symm_apply, LieModuleEquiv.apply_symm_apply] at this
    simpa using congrArg γ.symm this
  · rintro rfl
    ext u v
    simp

omit [LieAlgebra K L] [LieModule K L M] [LieModule K L N] in
theorem compEquiv_smul (f : M →ₗ[K] N →ₗ[K] P) (c : K) (α : M' ≃ₗ⁅K,L⁆ M) (β : N' ≃ₗ⁅K,L⁆ N)
    (γ : P ≃ₗ⁅K,L⁆ P') :
    (((c • f).compl₁₂ (α : M' →ₗ[K] M) (β : N' →ₗ[K] N)).compr₂ (γ : P →ₗ[K] P')) =
      c • ((f.compl₁₂ (α : M' →ₗ[K] M) (β : N' →ₗ[K] N)).compr₂ (γ : P →ₗ[K] P')) := by
  ext u v
  simp

omit [LieAlgebra K L] [LieModule K L M] [LieModule K L N] in
theorem compEquiv_injective (α : M' ≃ₗ⁅K,L⁆ M) (β : N' ≃ₗ⁅K,L⁆ N) (γ : P ≃ₗ⁅K,L⁆ P') :
    Function.Injective fun f : M →ₗ[K] N →ₗ[K] P =>
      ((f.compl₁₂ (α : M' →ₗ[K] M) (β : N' →ₗ[K] N)).compr₂ (γ : P →ₗ[K] P')) := by
  intro f g h
  have h' : (((f - g).compl₁₂ (α : M' →ₗ[K] M) (β : N' →ₗ[K] N)).compr₂ (γ : P →ₗ[K] P')) = 0 := by
    ext u v
    have := LinearMap.congr_fun₂ h u v
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply] at this ⊢
    change γ (f (α u) (β v)) = γ (g (α u) (β v)) at this
    simp [this]
  exact sub_eq_zero.mp ((compEquiv_eq_zero_iff _ α β γ).mp h')

end Equivariant

namespace Sl2

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem directSum_ext {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, LieRingModule (sl (Fin 2) K) (A i)]
    [∀ i, LieModule K (sl (Fin 2) K) (A i)] {k : ℕ}
    (φ ψ : (⨁ i, A i) →ₗ⁅K, sl (Fin 2) K⁆ V K k)
    (h : ∀ i, φ.comp (DirectSum.lieModuleOf K ι (sl (Fin 2) K) A i) =
      ψ.comp (DirectSum.lieModuleOf K ι (sl (Fin 2) K) A i)) : φ = ψ := by
  ext v
  induction v using DirectSum.induction_on with
  | zero => simp
  | of i x => exact LieModuleHom.congr_fun (h i) x
  | add v w hv hw => rw [map_add, map_add, hv, hw]

/-- Equivariant maps `V(m) ⊗ V(n) → V(k)` of split sl₂ are proportional. -/
theorem tensor_hom_eq_smul (m n k : ℕ) (φ ψ : V K m ⊗[K] V K n →ₗ⁅K, sl (Fin 2) K⁆ V K k)
    (hψ : ψ ≠ 0) : ∃ c : K, φ = c • ψ := by
  obtain ⟨E⟩ := tensor_equiv K m n
  let w : Fin (min m n + 1) → ℕ := fun j => m + n - 2 * j.val
  let ι := DirectSum.lieModuleOf K (Fin (min m n + 1)) (sl (Fin 2) K) (fun j => V K (w j))
  let φ' := φ.comp E.symm.toLieModuleHom
  let ψ' := ψ.comp E.symm.toLieModuleHom
  have hψ' : ψ' ≠ 0 := by
    intro h0
    apply hψ
    ext t
    have := LieModuleHom.congr_fun h0 (E t)
    simpa [ψ'] using this
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ψ'.comp (ι j₀) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hψ' (directSum_ext ψ' 0 fun j => by rw [hall j]; rfl)
  have hw₀ : w j₀ = k := eq_of_lieModuleHom_ne_zero _ hj₀
  obtain ⟨c, hc⟩ := lieModuleHom_eq_smul (φ'.comp (ι j₀)) (ψ'.comp (ι j₀)) hj₀
  have hzero (χ : V K m ⊗[K] V K n →ₗ⁅K, sl (Fin 2) K⁆ V K k) (j : Fin (min m n + 1))
      (hj : j ≠ j₀) : (χ.comp E.symm.toLieModuleHom).comp (ι j) = 0 := by
    by_contra hne
    have := eq_of_lieModuleHom_ne_zero _ hne
    apply hj
    apply Fin.ext
    have h1 := j.isLt
    have h2 := j₀.isLt
    simp only [w] at this hw₀
    omega
  refine ⟨c, ?_⟩
  have h' : φ' = c • ψ' := by
    apply directSum_ext
    intro j
    by_cases hj : j = j₀
    · subst hj
      rw [hc]
      rfl
    · rw [hzero φ j hj]
      change 0 = c • ψ'.comp (ι j)
      rw [hzero ψ j hj, smul_zero]
  ext t
  have := LieModuleHom.congr_fun h' (E t)
  simpa [φ', ψ'] using this

/-- Equivariant maps `V(m) ⊗ V(n) → V(k)` vanish unless `k = m + n - 2j` with `j ≤ min m n`. -/
theorem tensor_hom_eq_zero (m n k : ℕ) (hk : ∀ j ≤ min m n, k ≠ m + n - 2 * j)
    (φ : V K m ⊗[K] V K n →ₗ⁅K, sl (Fin 2) K⁆ V K k) : φ = 0 := by
  obtain ⟨E⟩ := tensor_equiv K m n
  let ι := DirectSum.lieModuleOf K (Fin (min m n + 1)) (sl (Fin 2) K)
    (fun j => V K (m + n - 2 * j.val))
  have h' : φ.comp E.symm.toLieModuleHom = 0 := by
    apply directSum_ext
    intro j
    by_contra hne
    exact hk j.val (Nat.lt_succ_iff.mp j.isLt) (eq_of_lieModuleHom_ne_zero _ hne).symm
  ext t
  have := LieModuleHom.congr_fun h' (E t)
  simpa using this

end Sl2

section Coordinates

variable {K : Type*} [Field K] {M N P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [AddCommGroup P] [Module K P] {m n k : ℕ}

/-- The bilinear map with a given coordinate tensor in given bases. -/
noncomputable def tensorBilin (bM : Basis (Fin m) K M) (bN : Basis (Fin n) K N)
    (bP : Basis (Fin k) K P) (T : Tensor m n k K) : M →ₗ[K] N →ₗ[K] P :=
  bM.constr K fun i => bN.constr K fun j => ∑ o, T i j o • bP o

theorem tensorBilin_basis (bM : Basis (Fin m) K M) (bN : Basis (Fin n) K N)
    (bP : Basis (Fin k) K P) (T : Tensor m n k K) (i : Fin m) (j : Fin n) :
    tensorBilin bM bN bP T (bM i) (bN j) = ∑ o, T i j o • bP o := by
  simp [tensorBilin]

theorem bilinearTensor_tensorBilin (bM : Basis (Fin m) K M) (bN : Basis (Fin n) K N)
    (bP : Basis (Fin k) K P) (T : Tensor m n k K) :
    bilinearTensor bM bN bP (tensorBilin bM bN bP T) = T := by
  funext i j o
  rw [bilinearTensor, tensorBilin_basis, map_sum]
  simp [Finsupp.single_apply]

theorem tensorBilin_bilinearTensor (bM : Basis (Fin m) K M) (bN : Basis (Fin n) K N)
    (bP : Basis (Fin k) K P) (f : M →ₗ[K] N →ₗ[K] P) :
    tensorBilin bM bN bP (bilinearTensor bM bN bP f) = f := by
  refine bM.ext fun i => bN.ext fun j => ?_
  rw [tensorBilin_basis]
  exact bP.sum_repr (f (bM i) (bN j))

/-- The coordinate condition for the equivariance of a tensor under one Lie algebra element with
the matrices `A`, `B`, `C` on the three factors. -/
def TensorEquivariantFor (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin k) (Fin k) K) (T : Tensor m n k K) : Prop :=
  ∀ i j o, ∑ a, A a i * T a j o + ∑ b, B b j * T i b o = ∑ c, C o c * T i j c

instance [DecidableEq K] (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin k) (Fin k) K) (T : Tensor m n k K) :
    Decidable (TensorEquivariantFor A B C T) := by
  unfold TensorEquivariantFor
  infer_instance

theorem TensorEquivariantFor.map {A : Matrix (Fin m) (Fin m) ℚ} {B : Matrix (Fin n) (Fin n) ℚ}
    {C : Matrix (Fin k) (Fin k) ℚ} {T : Tensor m n k ℚ} [CharZero K]
    (h : TensorEquivariantFor A B C T) :
    TensorEquivariantFor (A.map (Rat.cast : ℚ → K)) (B.map (Rat.cast : ℚ → K))
      (C.map (Rat.cast : ℚ → K)) (fun i j o => (T i j o : K)) := by
  intro i j o
  have := congrArg (Rat.cast : ℚ → K) (h i j o)
  push_cast at this
  simpa [Matrix.map_apply] using this

variable {L : Type*} [LieRing L] [LieAlgebra K L] [LieRingModule L M] [LieModule K L M]
  [LieRingModule L N] [LieModule K L N] [LieRingModule L P] [LieModule K L P]

/-- The coordinate condition with the matrices of a Lie algebra element is equivalent to the
equivariance identity for that element. -/
theorem tensorEquivariantFor_iff (bM : Basis (Fin m) K M) (bN : Basis (Fin n) K N)
    (bP : Basis (Fin k) K P) (x : L) (f : M →ₗ[K] N →ₗ[K] P) :
    TensorEquivariantFor (LieMatrixRep.ofLieModule (L := L) bM x)
        (LieMatrixRep.ofLieModule (L := L) bN x) (LieMatrixRep.ofLieModule (L := L) bP x)
        (bilinearTensor bM bN bP f) ↔
      ∀ u v, f ⁅x, u⁆ v + f u ⁅x, v⁆ = ⁅x, f u v⁆ := by
  have hM (i : Fin m) : ⁅x, bM i⁆ = ∑ a, LieMatrixRep.ofLieModule (L := L) bM x a i • bM a := by
    simp only [LieMatrixRep.ofLieModule_apply]
    exact (bM.sum_repr _).symm
  have hN (j : Fin n) : ⁅x, bN j⁆ = ∑ b, LieMatrixRep.ofLieModule (L := L) bN x b j • bN b := by
    simp only [LieMatrixRep.ofLieModule_apply]
    exact (bN.sum_repr _).symm
  have hP (o : Fin k) (w : P) : bP.repr ⁅x, w⁆ o =
      ∑ c, LieMatrixRep.ofLieModule (L := L) bP x o c * bP.repr w c := by
    conv_lhs => rw [← bP.sum_repr w]
    simp only [lie_sum, lie_smul, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, LieMatrixRep.ofLieModule_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have key (i : Fin m) (j : Fin n) (o : Fin k) :
      bP.repr (f ⁅x, bM i⁆ (bN j) + f (bM i) ⁅x, bN j⁆ - ⁅x, f (bM i) (bN j)⁆) o =
        (∑ a, LieMatrixRep.ofLieModule (L := L) bM x a i * bilinearTensor bM bN bP f a j o +
          ∑ b, LieMatrixRep.ofLieModule (L := L) bN x b j * bilinearTensor bM bN bP f i b o) -
        ∑ c, LieMatrixRep.ofLieModule (L := L) bP x o c * bilinearTensor bM bN bP f i j c := by
    rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply, hM, hN, hP]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, bilinearTensor]
  constructor
  · intro h
    let E : M →ₗ[K] N →ₗ[K] P :=
      f.comp (LieModule.toEnd K L M x) + f.compl₂ (LieModule.toEnd K L N x) -
        f.compr₂ (LieModule.toEnd K L P x)
    have hE : E = 0 := by
      refine bM.ext fun i => bN.ext fun j => bP.repr.injective (Finsupp.ext fun o => ?_)
      have h1 := key i j o
      rw [h i j o, sub_self] at h1
      simpa [E] using h1
    intro u v
    have := LinearMap.congr_fun₂ hE u v
    simp only [E, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply, LinearMap.compr₂_apply, LieModule.toEnd_apply_apply,
      LinearMap.zero_apply] at this
    exact sub_eq_zero.mp this
  · intro h i j o
    have := key i j o
    rw [h, sub_self, map_zero, Finsupp.zero_apply] at this
    linear_combination -this

end Coordinates

section Closure

variable {K L M N P : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
  [AddCommGroup P] [Module K P] [LieRingModule L P] [LieModule K L P]

/-- The Lie algebra elements for which a bilinear map satisfies the equivariance identity. -/
def EquivariantAt (f : M →ₗ[K] N →ₗ[K] P) (x : L) : Prop :=
  ∀ u v, f ⁅x, u⁆ v + f u ⁅x, v⁆ = ⁅x, f u v⁆

omit [LieAlgebra K L] [LieModule K L M] [LieModule K L N] [LieModule K L P] in
theorem EquivariantAt.lie {f : M →ₗ[K] N →ₗ[K] P} {x y : L} (hx : EquivariantAt f x)
    (hy : EquivariantAt f y) : EquivariantAt f ⁅x, y⁆ := by
  intro u v
  rw [lie_lie, lie_lie, lie_lie, map_sub, LinearMap.sub_apply, map_sub, ← hy u v, lie_add,
    ← hx ⁅y, u⁆ v, ← hx u ⁅y, v⁆, ← hx u v, lie_add, ← hy ⁅x, u⁆ v, ← hy u ⁅x, v⁆]
  abel

omit [LieAlgebra K L] [LieModule K L M] [LieModule K L N] [LieModule K L P] in
theorem EquivariantAt.add {f : M →ₗ[K] N →ₗ[K] P} {x y : L} (hx : EquivariantAt f x)
    (hy : EquivariantAt f y) : EquivariantAt f (x + y) := by
  intro u v
  rw [add_lie, add_lie, add_lie, map_add, LinearMap.add_apply, map_add, ← hx u v, ← hy u v]
  abel

theorem EquivariantAt.smul {f : M →ₗ[K] N →ₗ[K] P} {x : L} (hx : EquivariantAt f x) (c : K) :
    EquivariantAt f (c • x) := by
  intro u v
  rw [smul_lie, smul_lie, smul_lie, map_smul, LinearMap.smul_apply, map_smul, ← smul_add, hx u v]

omit [LieAlgebra K L] [LieModule K L M] [LieModule K L N] [LieModule K L P] in
theorem isLieEquivariant_iff_forall {f : M →ₗ[K] N →ₗ[K] P} :
    IsLieEquivariant L f ↔ ∀ x : L, EquivariantAt f x := Iff.rfl

end Closure

namespace SO3Rep

variable {K : Type*} [Field K] [CharZero K]

/-- The coordinate condition, in the rational bases, for a tensor to define an so(3)-equivariant
bilinear map `V_l × V_m → V_k`: equivariance under rotations about the `x`- and `z`-axes. -/
def IsEquivariantTensor (l m k : ℕ) (T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K) : Prop :=
  TensorEquivariantFor ((rotXMatrix l).map (Rat.cast : ℚ → K)) ((rotXMatrix m).map Rat.cast)
      ((rotXMatrix k).map Rat.cast) T ∧
    TensorEquivariantFor ((rotZMatrix l).map (Rat.cast : ℚ → K)) ((rotZMatrix m).map Rat.cast)
      ((rotZMatrix k).map Rat.cast) T

theorem equivariantAt_of_soX_soZ {l m k : ℕ}
    {f : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k} (hX : EquivariantAt f (soX K))
    (hZ : EquivariantAt f (soZ K)) : IsLieEquivariant (so (Fin 3) K) f := by
  have hY : EquivariantAt f (soY K) := by
    rw [← lie_soZ_soX]
    exact hZ.lie hX
  intro A
  rw [← soBasis.sum_repr A, Fin.sum_univ_three, soBasis_zero, soBasis_one, soBasis_two]
  exact ((hX.smul _).add (hY.smul _)).add (hZ.smul _)

/-- The coordinate condition in the rational bases is equivalent to so(3)-equivariance. -/
theorem isEquivariantTensor_iff {l m k : ℕ}
    (f : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k) :
    IsEquivariantTensor l m k (bilinearTensor (basis K l) (basis K m) (basis K k) f) ↔
      IsLieEquivariant (so (Fin 3) K) f := by
  have hX := tensorEquivariantFor_iff (basis K l) (basis K m) (basis K k) (soX K) f
  have hZ := tensorEquivariantFor_iff (basis K l) (basis K m) (basis K k) (soZ K) f
  rw [ofLieModule_soX, ofLieModule_soX, ofLieModule_soX] at hX
  rw [ofLieModule_soZ, ofLieModule_soZ, ofLieModule_soZ] at hZ
  constructor
  · rintro ⟨h1, h2⟩
    exact equivariantAt_of_soX_soZ (hX.mp h1) (hZ.mp h2)
  · intro h
    exact ⟨hX.mpr (h (soX K)), hZ.mpr (h (soZ K))⟩

end SO3Rep

namespace Sl2

variable {K : Type*} [Field K] [CharZero K]

/-- Two equivariant bilinear maps `V(a) × V(b) → V(c)`, the second nonzero, are proportional. -/
theorem bilin_eq_smul {a b c : ℕ} {f g : V K a →ₗ[K] V K b →ₗ[K] V K c}
    (hf : IsLieEquivariant (sl (Fin 2) K) f) (hg : IsLieEquivariant (sl (Fin 2) K) g)
    (hg0 : g ≠ 0) : ∃ t : K, f = t • g := by
  obtain ⟨t, ht⟩ := tensor_hom_eq_smul a b c hf.toLieModuleHom hg.toLieModuleHom
    (hg.toLieModuleHom_ne_zero hg0)
  refine ⟨t, ?_⟩
  ext u v
  have := LieModuleHom.congr_fun ht (u ⊗ₜ v)
  simpa using this

/-- Equivariant bilinear maps `V(a) × V(b) → V(c)` vanish unless `c = a + b - 2j` with
`j ≤ min a b`. -/
theorem bilin_eq_zero {a b c : ℕ} (hc : ∀ j ≤ min a b, c ≠ a + b - 2 * j)
    {f : V K a →ₗ[K] V K b →ₗ[K] V K c} (hf : IsLieEquivariant (sl (Fin 2) K) f) : f = 0 := by
  have h := tensor_hom_eq_zero a b c hc hf.toLieModuleHom
  ext u v
  have := LieModuleHom.congr_fun h (u ⊗ₜ v)
  simpa using this

end Sl2

namespace SU2Rep

variable {K : Type*} [Field K] [CharZero K]

/-- The degrees `a, b, c` of binary forms admit a nonzero equivariant bilinear map when
`c = a + b - 2j` with `j ≤ min a b`. -/
def Admissible (a b c : ℕ) : Prop := ∃ j ≤ min a b, c = a + b - 2 * j

/-- Admissibility is the triangle inequality for the spins `a/2, b/2, c/2` together with the
integrality of `(a + b + c)/2`. -/
theorem admissible_iff (a b c : ℕ) :
    Admissible a b c ↔ c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c ∧ Even (a + b + c) := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨by omega, by omega, by omega, ⟨a + b - j, by omega⟩⟩
  · rintro ⟨h1, h2, h3, ⟨r, hr⟩⟩
    exact ⟨(a + b - c) / 2, by omega, by omega⟩

instance (a b c : ℕ) : Decidable (Admissible a b c) :=
  decidable_of_iff _ (admissible_iff a b c).symm

omit [CharZero K] in
theorem isLieEquivariant_transvectantBilin (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) :
    IsLieEquivariant (sl (Fin 2) K) (transvectantBilin (K := K) r m n hm hn) :=
  transvectantBilin_lie r m n hm hn

private noncomputable def toVBilin {a b c : ℕ} (f : SU2Rep K a →ₗ[K] SU2Rep K b →ₗ[K] SU2Rep K c) :
    Sl2.V K a →ₗ[K] Sl2.V K b →ₗ[K] Sl2.V K c :=
  (f.compl₁₂ ((equivHighestWeight K a : Sl2.V K a ≃ₗ⁅K, sl (Fin 2) K⁆ SU2Rep K a) :
      Sl2.V K a →ₗ[K] SU2Rep K a)
    ((equivHighestWeight K b : Sl2.V K b ≃ₗ⁅K, sl (Fin 2) K⁆ SU2Rep K b) :
      Sl2.V K b →ₗ[K] SU2Rep K b)).compr₂
    ((equivHighestWeight K c).symm : SU2Rep K c →ₗ[K] Sl2.V K c)

/-- Two equivariant bilinear maps of binary forms, the second nonzero, are proportional. -/
theorem equivariant_eq_smul {a b c : ℕ} {f g : SU2Rep K a →ₗ[K] SU2Rep K b →ₗ[K] SU2Rep K c}
    (hf : IsLieEquivariant (sl (Fin 2) K) f) (hg : IsLieEquivariant (sl (Fin 2) K) g)
    (hg0 : g ≠ 0) : ∃ t : K, f = t • g := by
  have hf' := hf.compEquiv (equivHighestWeight K a) (equivHighestWeight K b)
    (equivHighestWeight K c).symm
  have hg' := hg.compEquiv (equivHighestWeight K a) (equivHighestWeight K b)
    (equivHighestWeight K c).symm
  obtain ⟨t, ht⟩ := Sl2.bilin_eq_smul hf' hg' (fun h => hg0 ((compEquiv_eq_zero_iff _ _ _ _).mp h))
  refine ⟨t, compEquiv_injective (equivHighestWeight K a) (equivHighestWeight K b)
    (equivHighestWeight K c).symm ?_⟩
  simp only [compEquiv_smul]
  exact ht

/-- Equivariant bilinear maps of binary forms vanish unless the degrees are admissible. -/
theorem equivariant_eq_zero {a b c : ℕ} (hc : ¬ Admissible a b c)
    {f : SU2Rep K a →ₗ[K] SU2Rep K b →ₗ[K] SU2Rep K c} (hf : IsLieEquivariant (sl (Fin 2) K) f) :
    f = 0 := by
  have hf' := hf.compEquiv (equivHighestWeight K a) (equivHighestWeight K b)
    (equivHighestWeight K c).symm
  refine (compEquiv_eq_zero_iff _ _ _ _).mp (Sl2.bilin_eq_zero (fun j hj h => hc ⟨j, hj, h⟩) hf')

end SU2Rep

namespace SU2Rep

variable {K : Type*} [Field K] [CharZero K]

theorem transvectantBilin_ne_zero (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) :
    transvectantBilin (K := K) r m n hm hn ≠ 0 := by
  intro h
  apply transvectantHom_ne_zero (K := K) r m n hm hn
  refine LieModuleHom.ext fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [transvectantHom_tmul, h]
    rfl
  | add t u ht hu =>
    rw [map_add, ht, hu]
    simp

/-- Admissible degrees of binary forms admit a nonzero equivariant bilinear map, the
transvectant. -/
theorem exists_equivariant {a b c : ℕ} (h : Admissible a b c) :
    ∃ f : SU2Rep K a →ₗ[K] SU2Rep K b →ₗ[K] SU2Rep K c,
      IsLieEquivariant (sl (Fin 2) K) f ∧ f ≠ 0 := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨transvectantBilin j a b (le_trans hj (min_le_left _ _)) (le_trans hj (min_le_right _ _)),
    isLieEquivariant_transvectantBilin _ _ _ _ _, transvectantBilin_ne_zero _ _ _ _ _⟩

end SU2Rep

namespace Sl2

variable {K : Type*} [Field K] [CharZero K]

/-- Highest weights `c = a + b - 2j` with `j ≤ min a b` admit a nonzero equivariant bilinear map
`V(a) × V(b) → V(c)`. -/
theorem exists_bilin {a b c : ℕ} (h : SU2Rep.Admissible a b c) :
    ∃ f : V K a →ₗ[K] V K b →ₗ[K] V K c, IsLieEquivariant (sl (Fin 2) K) f ∧ f ≠ 0 := by
  obtain ⟨g, hg, hg0⟩ := SU2Rep.exists_equivariant (K := K) h
  refine ⟨_, hg.compEquiv (SU2Rep.equivHighestWeight K a) (SU2Rep.equivHighestWeight K b)
    (SU2Rep.equivHighestWeight K c).symm, fun h0 => hg0 ((compEquiv_eq_zero_iff _ _ _ _).mp h0)⟩

end Sl2

namespace SO3Rep

variable {K : Type*} [Field K] [CharZero K]

/-- The triangle condition `|l - m| ≤ k ≤ l + m`. -/
def Triangle (l m k : ℕ) : Prop := k ≤ l + m ∧ l ≤ m + k ∧ m ≤ l + k

instance (l m k : ℕ) : Decidable (Triangle l m k) := by
  unfold Triangle
  infer_instance

theorem admissible_iff_triangle (l m k : ℕ) :
    SU2Rep.Admissible (2 * l) (2 * m) (2 * k) ↔ Triangle l m k := by
  rw [SU2Rep.admissible_iff]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, by omega, ⟨l + m + k, by ring⟩⟩

variable (i : K) (hi : i * i = -1)

/-- A bilinear map of harmonic polynomials viewed on the sl₂ models. -/
noncomputable def asSl2Bilin {l m k : ℕ} (f : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k) :
    AsSl2 i hi l →ₗ[K] AsSl2 i hi m →ₗ[K] AsSl2 i hi k := f

theorem isLieEquivariant_asSl2Bilin {l m k : ℕ}
    {f : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k}
    (hf : IsLieEquivariant (so (Fin 3) K) f) :
    IsLieEquivariant (sl (Fin 2) K) (asSl2Bilin i hi f) := fun _ u v => hf _ u v

/-- A bilinear map of the sl₂ models viewed on harmonic polynomials. -/
noncomputable def ofAsSl2Bilin {l m k : ℕ} (f : AsSl2 i hi l →ₗ[K] AsSl2 i hi m →ₗ[K] AsSl2 i hi k) :
    SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k := f

theorem isLieEquivariant_ofAsSl2Bilin {l m k : ℕ}
    {f : AsSl2 i hi l →ₗ[K] AsSl2 i hi m →ₗ[K] AsSl2 i hi k}
    (hf : IsLieEquivariant (sl (Fin 2) K) f) :
    IsLieEquivariant (so (Fin 3) K) (ofAsSl2Bilin i hi f) := by
  intro x u v
  have h := hf (soEquivSl2 i hi x) (toAsSl2 i hi l u) (toAsSl2 i hi m v)
  rw [lie_toAsSl2, lie_toAsSl2] at h
  have h3 := lie_toAsSl2 i hi k x (ofAsSl2Bilin i hi f u v)
  exact h.trans h3

include hi in
/-- Equivariant bilinear maps `V_l × V_m → V_k` of so(3) vanish unless the triangle condition
holds, over a field of characteristic zero containing a square root of minus one. -/
theorem equivariant_eq_zero {l m k : ℕ} (hT : ¬ Triangle l m k)
    {f : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k} (hf : IsLieEquivariant (so (Fin 3) K) f) :
    f = 0 := by
  have h1 := (isLieEquivariant_asSl2Bilin i hi hf).compEquiv (equivV i hi l) (equivV i hi m)
    (equivV i hi k).symm
  have h2 := Sl2.bilin_eq_zero (fun j hj h => hT ((admissible_iff_triangle l m k).mp ⟨j, hj, h⟩)) h1
  have h3 : asSl2Bilin i hi f = 0 := (compEquiv_eq_zero_iff _ _ _ _).mp h2
  exact h3

include hi in
/-- Two equivariant bilinear maps `V_l × V_m → V_k` of so(3), the second nonzero, are
proportional, over a field of characteristic zero containing a square root of minus one. -/
theorem equivariant_eq_smul {l m k : ℕ} {f g : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k}
    (hf : IsLieEquivariant (so (Fin 3) K) f) (hg : IsLieEquivariant (so (Fin 3) K) g)
    (hg0 : g ≠ 0) : ∃ t : K, f = t • g := by
  have hf' := (isLieEquivariant_asSl2Bilin i hi hf).compEquiv (equivV i hi l) (equivV i hi m)
    (equivV i hi k).symm
  have hg' := (isLieEquivariant_asSl2Bilin i hi hg).compEquiv (equivV i hi l) (equivV i hi m)
    (equivV i hi k).symm
  have hg0' : asSl2Bilin i hi g ≠ 0 := hg0
  obtain ⟨t, ht⟩ := Sl2.bilin_eq_smul hf' hg'
    (fun h => hg0' ((compEquiv_eq_zero_iff _ _ _ _).mp h))
  have h3 : asSl2Bilin i hi f = t • asSl2Bilin i hi g := by
    refine compEquiv_injective (equivV i hi l) (equivV i hi m) (equivV i hi k).symm ?_
    simp only [compEquiv_smul]
    exact ht
  exact ⟨t, h3⟩

include hi in
/-- Under the triangle condition there is a nonzero equivariant bilinear map `V_l × V_m → V_k`
of so(3), over a field of characteristic zero containing a square root of minus one. -/
theorem exists_equivariant {l m k : ℕ} (hT : Triangle l m k) :
    ∃ f : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k,
      IsLieEquivariant (so (Fin 3) K) f ∧ f ≠ 0 := by
  obtain ⟨g, hg, hg0⟩ := Sl2.exists_bilin (K := K) ((admissible_iff_triangle l m k).mpr hT)
  have h1 := hg.compEquiv (equivV i hi l).symm (equivV i hi m).symm (equivV i hi k)
  refine ⟨ofAsSl2Bilin i hi _, isLieEquivariant_ofAsSl2Bilin i hi h1, fun h0 => hg0 ?_⟩
  exact (compEquiv_eq_zero_iff _ _ _ _).mp h0

end SO3Rep

section Normalization

variable {ι : Type*} [Fintype ι] (ord : ι → ℕ)

/-- The rational normalization rule for a vector of rationals indexed by a finite set with a
fixed order: integer entries with greatest common divisor one, and a positive first nonzero
entry in the order. -/
structure IsNormalizedVec (v : ι → ℚ) : Prop where
  integral : ∀ p, (v p).den = 1
  gcd_eq_one : (Finset.univ : Finset ι).gcd (fun p => (v p).num) = 1
  first_pos : ∃ p, 0 < v p ∧ ∀ q, ord q < ord p → v q = 0

variable {ord}

private theorem num_eq_of_den (x : ℚ) (hx : x.den = 1) : (x.num : ℚ) = x :=
  Rat.coe_int_num_of_den_eq_one hx

/-- Two normalized vectors on the same line are equal: the only scalar preserving the rule is
one. -/
theorem IsNormalizedVec.eq_one_of_smul (hord : Function.Injective ord) {v : ι → ℚ} {t : ℚ}
    (hv : IsNormalizedVec ord v) (htv : IsNormalizedVec ord (t • v)) : t = 1 := by
  have hden_dvd : ∀ p ∈ (Finset.univ : Finset ι), (t.den : ℤ) ∣ (v p).num := by
    intro p _
    have h1 : ((t * v p).num : ℚ) = t * v p := num_eq_of_den _ (htv.integral p)
    have h2 : (t.num : ℚ) * (v p).num = (t.den : ℚ) * (t * v p).num := by
      rw [h1, num_eq_of_den _ (hv.integral p)]
      have ht : (t.num : ℚ) = t * t.den := (Rat.mul_den_eq_num t).symm
      rw [ht]
      ring
    have h3 : t.num * (v p).num = (t.den : ℤ) * (t * v p).num := by exact_mod_cast h2
    refine Int.dvd_of_dvd_mul_right_of_gcd_one ⟨(t * v p).num, h3⟩ ?_
    rw [Int.gcd_comm]
    exact t.reduced
  have hden : t.den = 1 := by
    have := (Finset.dvd_gcd_iff).mpr hden_dvd
    rw [hv.gcd_eq_one] at this
    have h' : (t.den : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) this
    exact_mod_cast h'
  have htz : (t.num : ℚ) = t := num_eq_of_den t hden
  have hentry (p : ι) : (t * v p).num = t.num * (v p).num := by
    have h1 : ((t * v p).num : ℚ) = t * v p := num_eq_of_den _ (htv.integral p)
    have h2 : ((t.num * (v p).num : ℤ) : ℚ) = t * v p := by
      push_cast
      rw [htz, num_eq_of_den _ (hv.integral p)]
    exact_mod_cast h1.trans h2.symm
  have hgcd : normalize t.num = 1 := by
    have h := htv.gcd_eq_one
    simp only [Pi.smul_apply, smul_eq_mul, hentry] at h
    rw [Finset.gcd_mul_left, hv.gcd_eq_one, mul_one] at h
    exact h
  obtain ⟨p, hp, hpz⟩ := hv.first_pos
  obtain ⟨p', hp', hpz'⟩ := htv.first_pos
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0] at hp'
    simp at hp'
  have hpp : p = p' := by
    apply hord
    rcases lt_trichotomy (ord p) (ord p') with h | h | h
    · have := hpz' p h
      simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at this
      rcases this with h0 | h0
      · exact absurd h0 ht0
      · exact absurd h0 hp.ne'
    · exact h
    · have := hpz p' h
      simp only [Pi.smul_apply, smul_eq_mul] at hp'
      rw [this, mul_zero] at hp'
      exact absurd hp' (lt_irrefl 0)
  subst hpp
  have htpos : 0 < t := by
    simp only [Pi.smul_apply, smul_eq_mul] at hp'
    exact pos_of_mul_pos_left hp' hp.le
  have hnum_pos : 0 ≤ t.num := Rat.num_nonneg.mpr htpos.le
  rw [Int.normalize_of_nonneg hnum_pos] at hgcd
  rw [← htz, hgcd, Int.cast_one]

/-- Every nonzero rational vector has a normalized nonzero multiple. -/
theorem exists_isNormalizedVec {v : ι → ℚ} (hv : v ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ IsNormalizedVec ord (t • v) := by
  classical
  obtain ⟨p₀, hp₀⟩ : ∃ p, v p ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv (funext h)
  let D : ℕ := ∏ p, (v p).den
  have hDpos : 0 < D := Finset.prod_pos fun p _ => (v p).den_pos
  have hdvd (p : ι) : (v p).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  let Z : ι → ℤ := fun p => ((D / (v p).den : ℕ) : ℤ) * (v p).num
  have hZ (p : ι) : (Z p : ℚ) = D * v p := by
    simp only [Z, Int.cast_mul, Int.cast_natCast]
    have hd0 : ((v p).den : ℚ) ≠ 0 := by exact_mod_cast (v p).den_nz
    rw [Nat.cast_div (hdvd p) hd0]
    conv_rhs => rw [← Rat.num_div_den (v p)]
    field_simp
  have hZ0 : Z p₀ ≠ 0 := by
    intro h
    have := hZ p₀
    rw [h, Int.cast_zero] at this
    exact hp₀ ((mul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast hDpos.ne'))
  obtain ⟨W, hW, hW1⟩ := Finset.extract_gcd Z ⟨p₀, Finset.mem_univ p₀⟩
  set g := (Finset.univ : Finset ι).gcd Z with hg
  have hg0 : g ≠ 0 := by
    intro h0
    apply hZ0
    have := hW p₀ (Finset.mem_univ _)
    rw [h0, zero_mul] at this
    exact this
  have hW0 : W p₀ ≠ 0 := by
    intro h0
    apply hZ0
    rw [hW p₀ (Finset.mem_univ _), h0, mul_zero]
  obtain ⟨P, hPmem, hPmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun p => W p ≠ 0) ord ⟨p₀, by simp [hW0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hPmem hPmin
  let s : ℤ := if 0 < W P then 1 else -1
  have hs : normalize s = 1 := by
    by_cases h : 0 < W P
    · simp [s, h]
    · simp only [s, h, ite_false]
      rw [Int.normalize_of_nonpos (by norm_num), neg_neg]
  have hsW : 0 < s * W P := by
    by_cases h : 0 < W P
    · simp [s, h]
    · have : W P < 0 := lt_of_le_of_ne (not_lt.mp h) hPmem
      simp only [s, h, ite_false]
      linarith
  let t : ℚ := s * D / g
  have htv (p : ι) : t * v p = ((s * W p : ℤ) : ℚ) := by
    have h1 : (D : ℚ) * v p = g * W p := by
      rw [← hZ p, hW p (Finset.mem_univ _)]
      push_cast
      ring
    simp only [t]
    push_cast
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    field_simp
    linear_combination s * h1
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := htv P
    rw [h0, zero_mul] at this
    have : (s * W P : ℤ) = 0 := by exact_mod_cast this.symm
    rw [this] at hsW
    exact lt_irrefl 0 hsW
  · intro p
    simp only [Pi.smul_apply, smul_eq_mul, htv p, Rat.den_intCast]
  · simp only [Pi.smul_apply, smul_eq_mul, htv, Rat.num_intCast]
    rw [Finset.gcd_mul_left, hs, one_mul, hW1]
  · refine ⟨P, ?_, fun q hq => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, htv P]
      exact_mod_cast hsW
    · simp only [Pi.smul_apply, smul_eq_mul, htv q]
      by_contra hne
      have hWq : W q ≠ 0 := by
        intro h0
        apply hne
        rw [h0, mul_zero, Int.cast_zero]
      exact absurd (hPmin q hWq) (not_le.mpr hq)

end Normalization

section TensorNormalization

variable {m n k : ℕ}

/-- The position of an entry of a tensor in the lexicographic order of its index triples. -/
def lexIndex (p : Fin m × Fin n × Fin k) : ℕ :=
  (finProdFinEquiv (finProdFinEquiv (p.1, p.2.1), p.2.2)).val

theorem lexIndex_injective : Function.Injective (lexIndex (m := m) (n := n) (k := k)) := by
  intro p q h
  have h1 := finProdFinEquiv.injective (Fin.val_injective h)
  obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
  obtain ⟨h2a, h2b⟩ := Prod.mk.inj (finProdFinEquiv.injective h1a)
  exact Prod.ext h2a (Prod.ext h2b h1b)

/-- The entries of a tensor as a function on index triples. -/
def tensorEntries (T : Tensor m n k ℚ) : Fin m × Fin n × Fin k → ℚ := fun p => T p.1 p.2.1 p.2.2

/-- The rational normalization rule for tensors: integer entries with greatest common divisor
one and a positive first nonzero entry in the lexicographic order of `(i, j, o)`. -/
abbrev IsNormalized (T : Tensor m n k ℚ) : Prop := IsNormalizedVec lexIndex (tensorEntries T)

instance (T : Tensor m n k ℚ) : Decidable (IsNormalized T) :=
  decidable_of_iff ((∀ p, ((tensorEntries T) p).den = 1) ∧
      (Finset.univ : Finset (Fin m × Fin n × Fin k)).gcd (fun p => ((tensorEntries T) p).num) = 1 ∧
      ∃ p, 0 < (tensorEntries T) p ∧ ∀ q, lexIndex q < lexIndex p → (tensorEntries T) q = 0)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem IsNormalized.ne_zero {T : Tensor m n k ℚ} (h : IsNormalized T) : T ≠ 0 := by
  intro h0
  obtain ⟨p, hp, -⟩ := h.first_pos
  simp [h0, tensorEntries] at hp

/-- A normalized tensor is the only normalized tensor on its line. -/
theorem IsNormalized.eq_of_eq_smul {T T' : Tensor m n k ℚ} (h : IsNormalized T)
    (h' : IsNormalized T') {t : ℚ} (ht : T' = t • T) : T' = T := by
  have h'' : IsNormalizedVec lexIndex (t • (tensorEntries T)) := by
    have : t • (tensorEntries T) = tensorEntries T' := by
      rw [ht]
      rfl
    rw [this]
    exact h'
  rw [ht, IsNormalizedVec.eq_one_of_smul lexIndex_injective h h'', one_smul]

/-- Every nonzero rational tensor has a normalized nonzero multiple. -/
theorem exists_isNormalized {T : Tensor m n k ℚ} (hT : T ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ IsNormalized (t • T) := by
  have hv : (tensorEntries T) ≠ 0 := by
    intro h0
    apply hT
    funext i j o
    exact congrFun h0 (i, j, o)
  obtain ⟨t, ht, htv⟩ := exists_isNormalizedVec (ord := lexIndex) hv
  exact ⟨t, ht, htv⟩

end TensorNormalization

namespace SO3Rep

variable {K : Type*} [Field K] [CharZero K]

theorem tensorBilin_smul {l m k : ℕ} (t : K) (T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K) :
    tensorBilin (basis K l) (basis K m) (basis K k) (t • T) =
      t • tensorBilin (basis K l) (basis K m) (basis K k) T := by
  refine (basis K l).ext fun i => (basis K m).ext fun j => ?_
  simp only [tensorBilin_basis, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rfl

theorem isEquivariantTensor_iff_tensorBilin {l m k : ℕ}
    (T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K) :
    IsEquivariantTensor l m k T ↔
      IsLieEquivariant (so (Fin 3) K) (tensorBilin (basis K l) (basis K m) (basis K k) T) := by
  rw [← isEquivariantTensor_iff, bilinearTensor_tensorBilin]

theorem tensorBilin_eq_zero_iff {l m k : ℕ} (T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K) :
    tensorBilin (basis K l) (basis K m) (basis K k) T = 0 ↔ T = 0 := by
  constructor
  · intro h
    rw [← bilinearTensor_tensorBilin (basis K l) (basis K m) (basis K k) T, h]
    funext i j o
    simp [bilinearTensor]
  · rintro rfl
    refine (basis K l).ext fun i => (basis K m).ext fun j => ?_
    simp [tensorBilin_basis]

variable (i : K) (hi : i * i = -1)

include hi in
/-- Equivariant tensors vanish unless the triangle condition holds. -/
theorem tensor_eq_zero {l m k : ℕ} (hT : ¬ Triangle l m k)
    {T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K} (h : IsEquivariantTensor l m k T) :
    T = 0 :=
  (tensorBilin_eq_zero_iff T).mp
    (equivariant_eq_zero i hi hT ((isEquivariantTensor_iff_tensorBilin T).mp h))

include hi in
/-- Two equivariant tensors, the second nonzero, are proportional. -/
theorem tensor_eq_smul {l m k : ℕ} {T₁ T₂ : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K}
    (h₁ : IsEquivariantTensor l m k T₁) (h₂ : IsEquivariantTensor l m k T₂) (h₂0 : T₂ ≠ 0) :
    ∃ t : K, T₁ = t • T₂ := by
  obtain ⟨t, ht⟩ := equivariant_eq_smul i hi ((isEquivariantTensor_iff_tensorBilin T₁).mp h₁)
    ((isEquivariantTensor_iff_tensorBilin T₂).mp h₂)
    (fun h0 => h₂0 ((tensorBilin_eq_zero_iff T₂).mp h0))
  refine ⟨t, ?_⟩
  rw [← bilinearTensor_tensorBilin (basis K l) (basis K m) (basis K k) T₁, ht,
    ← tensorBilin_smul, bilinearTensor_tensorBilin]

include hi in
/-- Under the triangle condition there is a nonzero equivariant tensor. -/
theorem exists_tensor {l m k : ℕ} (hT : Triangle l m k) :
    ∃ T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K, IsEquivariantTensor l m k T ∧ T ≠ 0 := by
  obtain ⟨f, hf, hf0⟩ := exists_equivariant i hi hT
  refine ⟨bilinearTensor (basis K l) (basis K m) (basis K k) f, (isEquivariantTensor_iff f).mpr hf,
    fun h0 => hf0 ?_⟩
  rw [← tensorBilin_bilinearTensor (basis K l) (basis K m) (basis K k) f, h0]
  exact (tensorBilin_eq_zero_iff 0).mpr rfl

end SO3Rep

section TensorEquivariantForLemmas

variable {m n k : ℕ}

theorem TensorEquivariantFor.smul {K : Type*} [Field K] {A : Matrix (Fin m) (Fin m) K}
    {B : Matrix (Fin n) (Fin n) K} {C : Matrix (Fin k) (Fin k) K} {T : Tensor m n k K}
    (h : TensorEquivariantFor A B C T) (t : K) : TensorEquivariantFor A B C (t • T) := by
  intro i j o
  have := h i j o
  simp only [Pi.smul_apply, smul_eq_mul]
  simp only [mul_left_comm _ t, ← Finset.mul_sum, ← mul_add, this]

theorem TensorEquivariantFor.of_map {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin m) (Fin m) ℚ} {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin k) (Fin k) ℚ}
    {T : Tensor m n k ℚ}
    (h : TensorEquivariantFor (A.map (Rat.cast : ℚ → K)) (B.map (Rat.cast : ℚ → K))
      (C.map (Rat.cast : ℚ → K)) (fun i j o => (T i j o : K))) :
    TensorEquivariantFor A B C T := by
  intro i j o
  have := h i j o
  simp only [Matrix.map_apply] at this
  exact_mod_cast this

/-- A `ℚ`-linear functional applied to a solution of rational linear equations gives a rational
solution. -/
theorem TensorEquivariantFor.dual {L : Type*} [Field L] [CharZero L]
    {A : Matrix (Fin m) (Fin m) ℚ} {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin k) (Fin k) ℚ}
    {T : Tensor m n k L}
    (h : TensorEquivariantFor (A.map (Rat.cast : ℚ → L)) (B.map (Rat.cast : ℚ → L))
      (C.map (Rat.cast : ℚ → L)) T) (φ : L →ₗ[ℚ] ℚ) :
    TensorEquivariantFor A B C (fun i j o => φ (T i j o)) := by
  intro i j o
  have := congrArg φ (h i j o)
  simp only [Matrix.map_apply, map_add, map_sum, ← Rat.smul_def, map_smul, smul_eq_mul] at this
  exact this

end TensorEquivariantForLemmas

namespace SO3Rep

/-- A rational tensor viewed over a field of characteristic zero. -/
def castTensor (K : Type*) [Field K] [CharZero K] {m n k : ℕ} (T : Tensor m n k ℚ) :
    Tensor m n k K :=
  fun i j o => (T i j o : K)

theorem isEquivariantTensor_rat_iff {l m k : ℕ} (T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ) :
    IsEquivariantTensor l m k T ↔
      TensorEquivariantFor (rotXMatrix l) (rotXMatrix m) (rotXMatrix k) T ∧
        TensorEquivariantFor (rotZMatrix l) (rotZMatrix m) (rotZMatrix k) T := by
  have hA {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : A.map (Rat.cast : ℚ → ℚ) = A := by
    ext a b
    simp
  simp only [IsEquivariantTensor, hA]

theorem isEquivariantTensor_cast {K : Type*} [Field K] [CharZero K] {l m k : ℕ}
    {T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ} :
    IsEquivariantTensor l m k (castTensor K T) ↔ IsEquivariantTensor l m k T := by
  rw [isEquivariantTensor_rat_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.of_map, h2.of_map⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.map, h2.map⟩

theorem castTensor_ne_zero {K : Type*} [Field K] [CharZero K] {m n k : ℕ}
    {T : Tensor m n k ℚ} (h : T ≠ 0) : castTensor K T ≠ 0 := by
  intro h0
  apply h
  funext i j o
  have := congrFun (congrFun (congrFun h0 i) j) o
  simpa [castTensor] using this

/-- Rational equivariant tensors vanish unless the triangle condition holds. -/
theorem rat_tensor_eq_zero {l m k : ℕ} (hT : ¬ Triangle l m k)
    {T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ} (h : IsEquivariantTensor l m k T) :
    T = 0 := by
  have h0 := tensor_eq_zero Complex.I Complex.I_mul_I hT (isEquivariantTensor_cast.mpr h)
  by_contra hne
  exact castTensor_ne_zero hne h0

/-- Two rational equivariant tensors, the second nonzero, are proportional over `ℚ`. -/
theorem rat_tensor_eq_smul {l m k : ℕ} {T₁ T₂ : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ}
    (h₁ : IsEquivariantTensor l m k T₁) (h₂ : IsEquivariantTensor l m k T₂) (h₂0 : T₂ ≠ 0) :
    ∃ t : ℚ, T₁ = t • T₂ := by
  obtain ⟨c, hc⟩ := tensor_eq_smul Complex.I Complex.I_mul_I (isEquivariantTensor_cast.mpr h₁)
    (isEquivariantTensor_cast.mpr h₂) (castTensor_ne_zero h₂0)
  obtain ⟨i, j, o, hp⟩ : ∃ i j o, T₂ i j o ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact h₂0 (funext fun i => funext fun j => funext fun o => hall i j o)
  have hcq : c = ((T₁ i j o / T₂ i j o : ℚ) : ℂ) := by
    have := congrFun (congrFun (congrFun hc i) j) o
    simp only [castTensor, Pi.smul_apply, smul_eq_mul] at this
    rw [Rat.cast_div, this, mul_div_assoc, div_self (by exact_mod_cast hp), mul_one]
  refine ⟨T₁ i j o / T₂ i j o, funext fun a => funext fun b => funext fun d => ?_⟩
  have := congrFun (congrFun (congrFun hc a) b) d
  simp only [castTensor, Pi.smul_apply, smul_eq_mul, hcq] at this
  exact_mod_cast this

/-- Under the triangle condition there is a nonzero rational equivariant tensor. -/
theorem rat_exists_tensor {l m k : ℕ} (hT : Triangle l m k) :
    ∃ T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ, IsEquivariantTensor l m k T ∧ T ≠ 0 := by
  obtain ⟨Tc, hTc, hTc0⟩ := exists_tensor Complex.I Complex.I_mul_I hT
  obtain ⟨i, j, o, hp⟩ : ∃ i j o, Tc i j o ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hTc0 (funext fun i => funext fun j => funext fun o => hall i j o)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (Tc i j o) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hp ((Module.forall_dual_apply_eq_zero_iff ℚ (Tc i j o)).mp hall)
  refine ⟨fun a b d => φ (Tc a b d), ?_, fun h0 => hφ ?_⟩
  · rw [isEquivariantTensor_rat_iff]
    exact ⟨hTc.1.dual φ, hTc.2.dual φ⟩
  · exact congrFun (congrFun (congrFun h0 i) j) o

theorem exists_normalized {l m k : ℕ} (hT : Triangle l m k) :
    ∃ T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ,
      IsEquivariantTensor l m k T ∧ IsNormalized T := by
  obtain ⟨T, hT', hT0⟩ := rat_exists_tensor hT
  obtain ⟨t, -, ht⟩ := exists_isNormalized hT0
  exact ⟨t • T, ⟨hT'.1.smul t, hT'.2.smul t⟩, ht⟩

end SO3Rep

/-- The Clebsch–Gordan tensor of SO(3) in the rational bases of solid harmonics: the unique
equivariant tensor `V_l × V_m → V_k` with integer entries of greatest common divisor one and a
positive first nonzero entry in the lexicographic order of `(i, j, o)`, under the triangle
condition, and zero otherwise. -/
noncomputable def clebschGordan (l m k : ℕ) : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ :=
  if h : SO3Rep.Triangle l m k then Classical.choose (SO3Rep.exists_normalized h) else 0

namespace SO3Rep

theorem clebschGordan_isEquivariant (l m k : ℕ) :
    IsEquivariantTensor l m k (clebschGordan l m k) := by
  unfold clebschGordan
  split_ifs with h
  · exact (Classical.choose_spec (exists_normalized h)).1
  · constructor <;> intro i j o <;> simp

theorem clebschGordan_isNormalized {l m k : ℕ} (h : Triangle l m k) :
    IsNormalized (clebschGordan l m k) := by
  unfold clebschGordan
  split_ifs
  exact (Classical.choose_spec (exists_normalized h)).2

theorem clebschGordan_of_not_triangle {l m k : ℕ} (h : ¬ Triangle l m k) :
    clebschGordan l m k = 0 := by
  unfold clebschGordan
  split_ifs
  rfl

/-- The Clebsch–Gordan tensor is nonzero exactly under the triangle condition. -/
theorem clebschGordan_ne_zero_iff (l m k : ℕ) : clebschGordan l m k ≠ 0 ↔ Triangle l m k := by
  constructor
  · intro h
    by_contra hT
    exact h (clebschGordan_of_not_triangle hT)
  · intro h
    exact (clebschGordan_isNormalized h).ne_zero

/-- Every rational equivariant tensor is a multiple of the Clebsch–Gordan tensor. -/
theorem eq_smul_clebschGordan {l m k : ℕ} {T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ}
    (h : IsEquivariantTensor l m k T) : ∃ t : ℚ, T = t • clebschGordan l m k := by
  by_cases hT : Triangle l m k
  · exact rat_tensor_eq_smul h (clebschGordan_isEquivariant l m k)
      ((clebschGordan_ne_zero_iff l m k).mpr hT)
  · exact ⟨0, by rw [rat_tensor_eq_zero hT h, zero_smul]⟩

/-- A normalized rational equivariant tensor is the Clebsch–Gordan tensor. -/
theorem eq_clebschGordan {l m k : ℕ} {T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ}
    (h : IsEquivariantTensor l m k T) (hn : IsNormalized T) : T = clebschGordan l m k := by
  have hT : Triangle l m k := by
    by_contra hT
    exact hn.ne_zero (rat_tensor_eq_zero hT h)
  obtain ⟨t, ht⟩ := eq_smul_clebschGordan h
  exact IsNormalized.eq_of_eq_smul (clebschGordan_isNormalized hT) hn ht

end SO3Rep

namespace SO3Rep

theorem curry_toLieModuleHom {K L M N P : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    [AddCommGroup P] [Module K P] [LieRingModule L P] {f : M →ₗ[K] N →ₗ[K] P}
    (hf : IsLieEquivariant L f) :
    TensorProduct.curry (hf.toLieModuleHom : M ⊗[K] N →ₗ[K] P) = f := by
  ext u v
  simp

/-- The border rank of the Clebsch–Gordan tensor of SO(3) is at least the largest of the three
dimensions under the triangle condition, by the conciseness of equivariant maps between
irreducible Lie modules. -/
theorem le_borderRank_clebschGordan {l m k : ℕ} (hT : Triangle l m k) :
    max (2 * l + 1) (max (2 * m + 1) (2 * k + 1)) ≤ borderRank (clebschGordan l m k) := by
  have hC : IsEquivariantTensor l m k (castTensor ℂ (clebschGordan l m k)) :=
    isEquivariantTensor_cast.mpr (clebschGordan_isEquivariant l m k)
  have hf := (isEquivariantTensor_iff_tensorBilin _).mp hC
  have hf0 : tensorBilin (basis ℂ l) (basis ℂ m) (basis ℂ k) (castTensor ℂ (clebschGordan l m k))
      ≠ 0 := fun h0 => castTensor_ne_zero ((clebschGordan_ne_zero_iff l m k).mpr hT)
        ((tensorBilin_eq_zero_iff _).mp h0)
  have _ := isIrreducible Complex.I Complex.I_mul_I l
  have _ := isIrreducible Complex.I Complex.I_mul_I m
  have _ := isIrreducible Complex.I Complex.I_mul_I k
  have h := LieEquivariant.le_borderRank (hf.toLieModuleHom_ne_zero hf0) (basis ℂ l) (basis ℂ m)
    (basis ℂ k)
  rw [curry_toLieModuleHom, bilinearTensor_tensorBilin] at h
  have hmap := borderRank_map (L := ℂ) (clebschGordan l m k)
  have hcast : (fun i j o => algebraMap ℚ ℂ (clebschGordan l m k i j o)) =
      castTensor ℂ (clebschGordan l m k) := by
    funext i j o
    simp [castTensor]
  rw [hcast] at hmap
  rw [← hmap]
  exact h

end SO3Rep

namespace SU2Rep

variable {K : Type*} [Field K] [CharZero K]

/-- The coordinate condition, in the monomial bases, for a tensor to define an sl₂-equivariant
bilinear map of binary forms of degrees `a, b` into binary forms of degree `c`: equivariance
under `e = x∂_y` and `f = y∂_x`. -/
def IsEquivariantTensor (a b c : ℕ) (T : Tensor (a + 1) (b + 1) (c + 1) K) : Prop :=
  TensorEquivariantFor ((eMatrix a).map (Int.cast : ℤ → K)) ((eMatrix b).map Int.cast)
      ((eMatrix c).map Int.cast) T ∧
    TensorEquivariantFor ((fMatrix a).map (Int.cast : ℤ → K)) ((fMatrix b).map Int.cast)
      ((fMatrix c).map Int.cast) T

omit [CharZero K] in
theorem isEquivariantTensor_iff {a b c : ℕ}
    (g : SU2Rep K a →ₗ[K] SU2Rep K b →ₗ[K] SU2Rep K c) :
    IsEquivariantTensor a b c
        (bilinearTensor (monomialBasis K a) (monomialBasis K b) (monomialBasis K c) g) ↔
      IsLieEquivariant (sl (Fin 2) K) g := by
  have hE := tensorEquivariantFor_iff (monomialBasis K a) (monomialBasis K b) (monomialBasis K c)
    (Sl2.e K) g
  have hF := tensorEquivariantFor_iff (monomialBasis K a) (monomialBasis K b) (monomialBasis K c)
    (Sl2.f K) g
  rw [ofLieModule_e, ofLieModule_e, ofLieModule_e] at hE
  rw [ofLieModule_f, ofLieModule_f, ofLieModule_f] at hF
  constructor
  · rintro ⟨h1, h2⟩
    have he : EquivariantAt g (Sl2.e K) := hE.mp h1
    have hf : EquivariantAt g (Sl2.f K) := hF.mp h2
    have hh : EquivariantAt g (Sl2.h K) := by
      rw [← Sl2.lie_e_f]
      exact he.lie hf
    intro x
    rw [← (Sl2.basis K).sum_repr x, Fin.sum_univ_three, Sl2.basis_zero, Sl2.basis_one,
      Sl2.basis_two]
    exact ((he.smul _).add (hf.smul _)).add (hh.smul _)
  · intro h
    exact ⟨hE.mpr (h (Sl2.e K)), hF.mpr (h (Sl2.f K))⟩

omit [CharZero K] in
theorem isEquivariantTensor_iff_tensorBilin {a b c : ℕ} (T : Tensor (a + 1) (b + 1) (c + 1) K) :
    IsEquivariantTensor a b c T ↔ IsLieEquivariant (sl (Fin 2) K)
      (tensorBilin (monomialBasis K a) (monomialBasis K b) (monomialBasis K c) T) := by
  rw [← isEquivariantTensor_iff, bilinearTensor_tensorBilin]

omit [CharZero K] in
theorem tensorBilin_eq_zero_iff {a b c : ℕ} (T : Tensor (a + 1) (b + 1) (c + 1) K) :
    tensorBilin (monomialBasis K a) (monomialBasis K b) (monomialBasis K c) T = 0 ↔ T = 0 := by
  constructor
  · intro h
    rw [← bilinearTensor_tensorBilin (monomialBasis K a) (monomialBasis K b) (monomialBasis K c) T,
      h]
    funext i j o
    simp [bilinearTensor]
  · rintro rfl
    refine (monomialBasis K a).ext fun i => (monomialBasis K b).ext fun j => ?_
    simp [tensorBilin_basis]

omit [CharZero K] in
theorem tensorBilin_smul {a b c : ℕ} (t : K) (T : Tensor (a + 1) (b + 1) (c + 1) K) :
    tensorBilin (monomialBasis K a) (monomialBasis K b) (monomialBasis K c) (t • T) =
      t • tensorBilin (monomialBasis K a) (monomialBasis K b) (monomialBasis K c) T := by
  refine (monomialBasis K a).ext fun i => (monomialBasis K b).ext fun j => ?_
  simp only [tensorBilin_basis, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rfl

/-- Equivariant tensors of binary forms vanish unless the degrees are admissible. -/
theorem tensor_eq_zero {a b c : ℕ} (hc : ¬ Admissible a b c) {T : Tensor (a + 1) (b + 1) (c + 1) K}
    (h : IsEquivariantTensor a b c T) : T = 0 :=
  (tensorBilin_eq_zero_iff T).mp (equivariant_eq_zero hc ((isEquivariantTensor_iff_tensorBilin T).mp h))

/-- Two equivariant tensors of binary forms, the second nonzero, are proportional. -/
theorem tensor_eq_smul {a b c : ℕ} {T₁ T₂ : Tensor (a + 1) (b + 1) (c + 1) K}
    (h₁ : IsEquivariantTensor a b c T₁) (h₂ : IsEquivariantTensor a b c T₂) (h₂0 : T₂ ≠ 0) :
    ∃ t : K, T₁ = t • T₂ := by
  obtain ⟨t, ht⟩ := equivariant_eq_smul ((isEquivariantTensor_iff_tensorBilin T₁).mp h₁)
    ((isEquivariantTensor_iff_tensorBilin T₂).mp h₂)
    (fun h0 => h₂0 ((tensorBilin_eq_zero_iff T₂).mp h0))
  refine ⟨t, ?_⟩
  rw [← bilinearTensor_tensorBilin (monomialBasis K a) (monomialBasis K b) (monomialBasis K c) T₁,
    ht, ← tensorBilin_smul, bilinearTensor_tensorBilin]

/-- The integer tensor of the transvectant `(f, g)ᵣ` in the monomial bases. -/
def su2Tensor (r a b : ℕ) : Tensor (a + 1) (b + 1) (a + b - 2 * r + 1) ℚ :=
  fun i j o => if o.val + r = i.val + j.val then (transvectantCoeff r i (a - i) j (b - j) : ℚ)
    else 0

omit [CharZero K] in
theorem bilinearTensor_transvectant (r a b : ℕ) (ha : r ≤ a) (hb : r ≤ b) :
    bilinearTensor (monomialBasis K a) (monomialBasis K b) (monomialBasis K (a + b - 2 * r))
      (transvectantBilin r a b ha hb) = fun i j o => (su2Tensor r a b i j o : K) := by
  funext i j o
  rw [bilinearTensor, monomialBasis_repr_transvectant, su2Tensor]
  split_ifs <;> simp

theorem su2Tensor_isEquivariant (r a b : ℕ) (ha : r ≤ a) (hb : r ≤ b) :
    IsEquivariantTensor (K := ℚ) a b (a + b - 2 * r) (su2Tensor r a b) := by
  have h := (isEquivariantTensor_iff (K := ℚ) (transvectantBilin r a b ha hb)).mpr
    (isLieEquivariant_transvectantBilin r a b ha hb)
  rw [bilinearTensor_transvectant] at h
  simpa using h

theorem su2Tensor_ne_zero (r a b : ℕ) (ha : r ≤ a) (hb : r ≤ b) : su2Tensor r a b ≠ 0 := by
  intro h0
  apply transvectantBilin_ne_zero (K := ℚ) r a b ha hb
  rw [← tensorBilin_bilinearTensor (monomialBasis ℚ a) (monomialBasis ℚ b)
    (monomialBasis ℚ (a + b - 2 * r)) (transvectantBilin r a b ha hb), bilinearTensor_transvectant]
  simp only [h0, Pi.zero_apply, Rat.cast_zero]
  exact (tensorBilin_eq_zero_iff (K := ℚ) _).mpr rfl

theorem exists_normalized {a b c : ℕ} (h : Admissible a b c) :
    ∃ T : Tensor (a + 1) (b + 1) (c + 1) ℚ, IsEquivariantTensor a b c T ∧ IsNormalized T := by
  obtain ⟨g, hg, hg0⟩ := exists_equivariant (K := ℚ) h
  have hT : IsEquivariantTensor a b c
      (bilinearTensor (monomialBasis ℚ a) (monomialBasis ℚ b) (monomialBasis ℚ c) g) :=
    (isEquivariantTensor_iff g).mpr hg
  have hT0 : bilinearTensor (monomialBasis ℚ a) (monomialBasis ℚ b) (monomialBasis ℚ c) g ≠ 0 := by
    intro h0
    apply hg0
    rw [← tensorBilin_bilinearTensor (monomialBasis ℚ a) (monomialBasis ℚ b) (monomialBasis ℚ c) g,
      h0]
    exact (tensorBilin_eq_zero_iff _).mpr rfl
  obtain ⟨t, -, ht⟩ := exists_isNormalized hT0
  exact ⟨_, ⟨hT.1.smul t, hT.2.smul t⟩, ht⟩

end SU2Rep

/-- The Clebsch–Gordan tensor of SU(2) for spins `a/2, b/2, c/2` in the monomial bases of binary
forms: the unique equivariant tensor with integer entries of greatest common divisor one and a
positive first nonzero entry in the lexicographic order of `(i, j, o)`, when the degrees are
admissible, and zero otherwise. -/
noncomputable def clebschGordanSU2 (a b c : ℕ) : Tensor (a + 1) (b + 1) (c + 1) ℚ :=
  if h : SU2Rep.Admissible a b c then Classical.choose (SU2Rep.exists_normalized h) else 0

namespace SU2Rep

theorem clebschGordanSU2_isEquivariant (a b c : ℕ) :
    IsEquivariantTensor a b c (clebschGordanSU2 a b c) := by
  unfold clebschGordanSU2
  split_ifs with h
  · exact (Classical.choose_spec (exists_normalized h)).1
  · constructor <;> intro i j o <;> simp

theorem clebschGordanSU2_isNormalized {a b c : ℕ} (h : Admissible a b c) :
    IsNormalized (clebschGordanSU2 a b c) := by
  unfold clebschGordanSU2
  split_ifs
  exact (Classical.choose_spec (exists_normalized h)).2

/-- The SU(2) Clebsch–Gordan tensor is nonzero exactly when the degrees are admissible: the
triangle condition for the spins together with the integrality of their sum. -/
theorem clebschGordanSU2_ne_zero_iff (a b c : ℕ) :
    clebschGordanSU2 a b c ≠ 0 ↔ Admissible a b c := by
  constructor
  · intro h
    by_contra hc
    apply h
    unfold clebschGordanSU2
    split_ifs
    rfl
  · intro h
    exact (clebschGordanSU2_isNormalized h).ne_zero

/-- A normalized equivariant tensor of binary forms is the SU(2) Clebsch–Gordan tensor. -/
theorem eq_clebschGordanSU2 {a b c : ℕ} {T : Tensor (a + 1) (b + 1) (c + 1) ℚ}
    (h : IsEquivariantTensor a b c T) (hn : IsNormalized T) : T = clebschGordanSU2 a b c := by
  have hc : Admissible a b c := by
    by_contra hc
    exact hn.ne_zero (tensor_eq_zero hc h)
  obtain ⟨t, ht⟩ := tensor_eq_smul h (clebschGordanSU2_isEquivariant a b c)
    ((clebschGordanSU2_ne_zero_iff a b c).mpr hc)
  exact IsNormalized.eq_of_eq_smul (clebschGordanSU2_isNormalized hc) hn ht

/-- The SU(2) Clebsch–Gordan tensor is a nonzero rational multiple of the transvectant tensor. -/
theorem clebschGordanSU2_eq_smul_su2Tensor (r a b : ℕ) (ha : r ≤ a) (hb : r ≤ b) :
    ∃ t : ℚ, t ≠ 0 ∧ clebschGordanSU2 a b (a + b - 2 * r) = t • su2Tensor r a b := by
  have hc : Admissible a b (a + b - 2 * r) := ⟨r, le_min ha hb, rfl⟩
  obtain ⟨t, ht⟩ := tensor_eq_smul (clebschGordanSU2_isEquivariant a b _)
    (su2Tensor_isEquivariant r a b ha hb) (su2Tensor_ne_zero r a b ha hb)
  refine ⟨t, fun h0 => ?_, ht⟩
  rw [h0, zero_smul] at ht
  exact (clebschGordanSU2_ne_zero_iff a b _).mpr hc ht

/-- The border rank of the SU(2) Clebsch–Gordan tensor is at least the largest of the three
dimensions when the degrees are admissible. -/
theorem le_borderRank_clebschGordanSU2 {a b c : ℕ} (h : Admissible a b c) :
    max (a + 1) (max (b + 1) (c + 1)) ≤ borderRank (clebschGordanSU2 a b c) := by
  have hf := (isEquivariantTensor_iff_tensorBilin _).mp (clebschGordanSU2_isEquivariant a b c)
  have hf0 : tensorBilin (monomialBasis ℚ a) (monomialBasis ℚ b) (monomialBasis ℚ c)
      (clebschGordanSU2 a b c) ≠ 0 := fun h0 =>
    (clebschGordanSU2_ne_zero_iff a b c).mpr h ((tensorBilin_eq_zero_iff _).mp h0)
  have hl := LieEquivariant.le_borderRank (hf.toLieModuleHom_ne_zero hf0) (monomialBasis ℚ a)
    (monomialBasis ℚ b) (monomialBasis ℚ c)
  rw [SO3Rep.curry_toLieModuleHom, bilinearTensor_tensorBilin] at hl
  exact hl

end SU2Rep

end OpenTanuki.RepresentationTheory
