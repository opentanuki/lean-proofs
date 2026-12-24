import OpenTanuki.RepresentationTheory.ClebschGordan
import Mathlib.LinearAlgebra.DirectSum.Finite

/-! The Clebsch–Gordan decompositions of SU(2) and SO(3).

A Lie module map from a module isomorphic to a direct sum of pairwise distinct highest-weight
sl₂ modules into another such direct sum, with every component nonzero, is bijective: each block
between highest-weight modules is zero or injective by Schur's lemma, and the nonzero blocks
form a permutation. For binary forms over a field of characteristic zero the transvectants
`(f, g)ᵣ`, `r = 0, …, min a b`, therefore assemble into an isomorphism
`V_a ⊗ V_b ≅ ⊕ᵣ V_(a+b-2r)`, equivariant for sl₂ and for the special linear and special unitary
groups. For harmonic polynomials, any family of nonzero so(3)-equivariant bilinear maps
`V_l × V_m → V_k`, `k = |l - m|, …, l + m`, assembles into an isomorphism over a field containing
a square root of minus one, and the rational Clebsch–Gordan tensors give the isomorphism
`V_l ⊗ V_m ≅ ⊕ₖ V_k` over `ℚ`. -/

namespace OpenTanuki.RepresentationTheory

open Module LieAlgebra.SpecialLinear LieAlgebra.Orthogonal
open scoped TensorProduct DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

section Blocks

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
  {P : κ → Type*} [∀ j, AddCommGroup (P j)] [∀ j, Module K (P j)]

omit [DecidableEq κ] in
/-- A linear map between direct sums is injective when every summand of the source is the
source of an injective block into some summand of the target, whose other blocks vanish. -/
theorem injective_of_blocks (Θ : (⨁ i, N i) →ₗ[K] ⨁ j, P j) (τ : κ → ι)
    (hτ : Function.Surjective τ)
    (hzero : ∀ j i, i ≠ τ j → ∀ v : N i, Θ (DirectSum.lof K ι N i v) j = 0)
    (hinj : ∀ j, Function.Injective fun v : N (τ j) => Θ (DirectSum.lof K ι N (τ j) v) j) :
    Function.Injective Θ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  ext i
  obtain ⟨j, rfl⟩ := hτ i
  have hsum : Θ v j = Θ (DirectSum.lof K ι N (τ j) (v (τ j))) j := by
    conv_lhs => rw [← DirectSum.sum_univ_of v]
    rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_eq_single (τ j)]
    · rfl
    · intro i _ hi
      exact hzero j i hi (v i)
    · simp
  apply hinj j
  change Θ (DirectSum.lof K ι N (τ j) (v (τ j))) j = Θ (DirectSum.lof K ι N (τ j) 0) j
  rw [← hsum, hv]
  simp

end Blocks

section LieSum

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] [∀ i, LieRingModule L (N i)]
  [∀ i, LieModule K L (N i)]

omit [LieRing L] [LieAlgebra K L] [LieRingModule L M] [LieModule K L M] [∀ i, LieRingModule L (N i)]
  [∀ i, LieModule K L (N i)] in
private theorem sum_lof_apply (φ : ∀ i, M →ₗ[K] N i) (x : M) (i : ι) :
    (∑ j, (DirectSum.lof K ι N j).comp (φ j)) x i = φ i x := by
  rw [LinearMap.sum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [DirectSum.lof_eq_of]
  · intro j _ hj
    rw [LinearMap.comp_apply, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ hj.symm
  · simp

/-- The Lie module map into a finite direct sum with given components. -/
noncomputable def lieSum (φ : ∀ i, M →ₗ⁅K,L⁆ N i) : M →ₗ⁅K,L⁆ ⨁ i, N i :=
  { ∑ i, (DirectSum.lof K ι N i).comp (φ i : M →ₗ[K] N i) with
    map_lie' := fun {x m} => by
      ext i
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, DirectSum.lie_module_bracket_apply,
        sum_lof_apply, LieModuleHom.coe_toLinearMap, LieModuleHom.map_lie] }

omit [LieAlgebra K L] [LieModule K L M] [∀ i, LieModule K L (N i)] in
@[simp] theorem lieSum_apply (φ : ∀ i, M →ₗ⁅K,L⁆ N i) (x : M) (i : ι) :
    lieSum φ x i = φ i x :=
  sum_lof_apply (fun j => (φ j : M →ₗ[K] N j)) x i

omit [LieAlgebra K L] [LieModule K L M] [Fintype ι] [DecidableEq ι] [∀ i, LieModule K L (N i)] in
/-- A bijective Lie module map as an equivalence of Lie modules. -/
noncomputable def lieModuleEquivOfBijective {P : Type*} [AddCommGroup P] [Module K P]
    [LieRingModule L P] (f : M →ₗ⁅K,L⁆ P) (h : Function.Bijective f) : M ≃ₗ⁅K,L⁆ P :=
  { LinearEquiv.ofBijective (f : M →ₗ[K] P) h with map_lie' := fun {x m} => f.map_lie x m }

omit [LieAlgebra K L] [LieModule K L M] [Fintype ι] [DecidableEq ι] [∀ i, LieModule K L (N i)] in
@[simp] theorem lieModuleEquivOfBijective_apply {P : Type*} [AddCommGroup P] [Module K P]
    [LieRingModule L P] (f : M →ₗ⁅K,L⁆ P) (h : Function.Bijective f) (x : M) :
    lieModuleEquivOfBijective f h x = f x := rfl

end LieSum

/-- An injective Lie module map between finite-dimensional modules of equal dimension over a field
is bijective. -/
theorem bijective_of_injective_of_finrank_eq {F L M P : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] [AddCommGroup M] [Module F M] [LieRingModule L M] [AddCommGroup P]
    [Module F P] [LieRingModule L P] [FiniteDimensional F M] [FiniteDimensional F P]
    (f : M →ₗ⁅F,L⁆ P) (hf : Function.Injective f) (h : finrank F M = finrank F P) :
    Function.Bijective f :=
  ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := (f : M →ₗ[F] P))).mp hf⟩

namespace Sl2

variable {K : Type*} [Field K] [CharZero K]

instance (n : ℕ) : FiniteDimensional K (V K n) :=
  (dividedPowerBasis K n).finiteDimensional_of_finite

omit [CharZero K] in
theorem finrank_V (n : ℕ) : finrank K (V K n) = n + 1 := by
  rw [finrank_eq_card_basis (dividedPowerBasis K n), Fintype.card_fin]

/-- A nonzero Lie module map between highest-weight modules of sl₂ is injective. -/
theorem injective_of_lieModuleHom_ne_zero {a b : ℕ} (φ : V K a →ₗ⁅K, sl (Fin 2) K⁆ V K b)
    (hφ : φ ≠ 0) : Function.Injective φ := by
  have _ := isIrreducible_highestWeight K a
  rw [← LieModuleHom.ker_eq_bot]
  refine (IsSimpleOrder.eq_bot_or_eq_top φ.ker).resolve_right fun ht => hφ ?_
  ext v
  have hv : v ∈ φ.ker := ht ▸ LieSubmodule.mem_top v
  exact LieModuleHom.mem_ker.mp hv

variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (sl (Fin 2) K) M]

/-- A Lie module map from a module isomorphic to a direct sum of pairwise distinct
highest-weight modules into a direct sum of pairwise distinct highest-weight modules, with at
least as many summands and every component nonzero, is bijective. -/
theorem bijective_of_component_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {c : ι → ℕ} {d : κ → ℕ} (hc : Function.Injective c)
    (hd : Function.Injective d) (hcard : Fintype.card ι ≤ Fintype.card κ)
    (E : M ≃ₗ⁅K, sl (Fin 2) K⁆ ⨁ i, V K (c i)) (Ψ : M →ₗ⁅K, sl (Fin 2) K⁆ ⨁ j, V K (d j))
    (hΨ : ∀ j, ∃ x, Ψ x j ≠ 0) : Function.Bijective Ψ := by
  let Θ : (⨁ i, V K (c i)) →ₗ⁅K, sl (Fin 2) K⁆ ⨁ j, V K (d j) :=
    Ψ.comp (E.symm : (⨁ i, V K (c i)) →ₗ⁅K, sl (Fin 2) K⁆ M)
  let B : ∀ j i, V K (c i) →ₗ⁅K, sl (Fin 2) K⁆ V K (d j) := fun j i =>
    (DirectSum.lieModuleComponent K κ (sl (Fin 2) K) (fun j => V K (d j)) j).comp
      (Θ.comp (DirectSum.lieModuleOf K ι (sl (Fin 2) K) (fun i => V K (c i)) i))
  have hB : ∀ j i v, B j i v = Θ (DirectSum.lof K ι (fun i => V K (c i)) i v) j :=
    fun _ _ _ => rfl
  have hex : ∀ j, ∃ i, B j i ≠ 0 := by
    intro j
    obtain ⟨x, hx⟩ := hΨ j
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hx
    have hΘ : Ψ x = Θ (E x) := by
      change Ψ x = Ψ (E.symm (E x))
      rw [LieModuleEquiv.symm_apply_apply]
    rw [hΘ, ← DirectSum.sum_univ_of (E x), map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← DirectSum.lof_eq_of K, ← hB, hall i]
    rfl
  choose τ hτ using hex
  have hcτ : ∀ j, c (τ j) = d j := fun j => eq_of_lieModuleHom_ne_zero _ (hτ j)
  have hτinj : Function.Injective τ := fun j j' h => hd (by rw [← hcτ, ← hcτ, h])
  have hτbij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).mpr
    ⟨hτinj, le_antisymm (Fintype.card_le_of_injective τ hτinj) hcard⟩
  have hΘinj : Function.Injective Θ := by
    refine injective_of_blocks (Θ : (⨁ i, V K (c i)) →ₗ[K] ⨁ j, V K (d j)) τ hτbij.2
      (fun j i hi v => ?_) (fun j => ?_)
    · have h0 : B j i = 0 := by
        by_contra hne
        exact hi (hc ((eq_of_lieModuleHom_ne_zero _ hne).trans (hcτ j).symm))
      change B j i v = 0
      rw [h0]
      rfl
    · exact injective_of_lieModuleHom_ne_zero (B j (τ j)) (hτ j)
  have hdim : finrank K (⨁ i, V K (c i)) = finrank K (⨁ j, V K (d j)) := by
    rw [Module.finrank_directSum, Module.finrank_directSum]
    simp only [finrank_V]
    rw [← Equiv.sum_comp (Equiv.ofBijective τ hτbij)]
    simp only [Equiv.ofBijective_apply, hcτ]
  have hΘbij : Function.Bijective Θ := ⟨hΘinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (Θ : (⨁ i, V K (c i)) →ₗ[K] ⨁ j, V K (d j)))).mp hΘinj⟩
  have hΨΘ : (Ψ : M → ⨁ j, V K (d j)) = Θ ∘ E := by
    funext x
    change Ψ x = Ψ (E.symm (E x))
    rw [LieModuleEquiv.symm_apply_apply]
  rw [hΨΘ]
  exact hΘbij.comp E.toLinearEquiv.bijective

end Sl2

namespace SU2Rep

section Decomposition

variable (K : Type*) [Field K]

theorem le_left_of_lt {a b r : ℕ} (hr : r < min a b + 1) : r ≤ a := by omega

theorem le_right_of_lt {a b r : ℕ} (hr : r < min a b + 1) : r ≤ b := by omega

/-- The transvectants `(f, g)ᵣ` for `r = 0, …, min a b`, as one sl₂ map from the tensor product of
binary forms of degrees `a` and `b` into the direct sum of binary forms of degrees
`a + b - 2r`. -/
noncomputable def transvectantSum (a b : ℕ) :
    SU2Rep K a ⊗[K] SU2Rep K b →ₗ⁅K, sl (Fin 2) K⁆
      ⨁ r : Fin (min a b + 1), SU2Rep K (a + b - 2 * r) :=
  lieSum fun r => transvectantHom r a b (le_left_of_lt r.isLt) (le_right_of_lt r.isLt)

variable {K}

@[simp] theorem transvectantSum_tmul {a b : ℕ} (f : SU2Rep K a) (g : SU2Rep K b)
    (r : Fin (min a b + 1)) :
    transvectantSum K a b (f ⊗ₜ g) r =
      transvectantBilin r a b (le_left_of_lt r.isLt) (le_right_of_lt r.isLt) f g := by
  rw [transvectantSum, lieSum_apply, transvectantHom_tmul]

theorem injective_sub_two_mul (a b : ℕ) :
    Function.Injective fun r : Fin (min a b + 1) => a + b - 2 * r.val := by
  intro r r' h
  have := r.isLt
  have := r'.isLt
  apply Fin.ext
  simp only at h
  omega

variable (K) in
/-- The transvectants assemble into a bijection from the tensor product of binary forms of degrees
`a` and `b` onto the direct sum of binary forms of degrees `a + b - 2r`, `r = 0, …, min a b`. -/
theorem bijective_transvectantSum [CharZero K] (a b : ℕ) : Function.Bijective (transvectantSum K a b) := by
  obtain ⟨E⟩ := Sl2.tensor_equiv K a b
  let E' := (tensorLieEquiv (equivHighestWeight K a) (equivHighestWeight K b)).symm.trans E
  let D := directSumLieEquiv fun r : Fin (min a b + 1) => equivHighestWeight K (a + b - 2 * r)
  let Ψ := (D.symm : (⨁ r : Fin (min a b + 1), SU2Rep K (a + b - 2 * r)) →ₗ⁅K, sl (Fin 2) K⁆
    ⨁ r : Fin (min a b + 1), Sl2.V K (a + b - 2 * r)).comp (transvectantSum K a b)
  have hΨ : ∀ r, ∃ x, Ψ x r ≠ 0 := by
    intro r
    have h0 := transvectantHom_ne_zero (K := K) r a b (le_left_of_lt r.isLt)
      (le_right_of_lt r.isLt)
    obtain ⟨x, hx⟩ : ∃ x, transvectantHom (K := K) r a b (le_left_of_lt r.isLt)
        (le_right_of_lt r.isLt) x ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact h0 (LieModuleHom.ext hall)
    refine ⟨x, fun hz => hx ?_⟩
    have h1 : transvectantSum K a b x r = equivHighestWeight K (a + b - 2 * r) (Ψ x r) := by
      have h2 : D (Ψ x) r = equivHighestWeight K (a + b - 2 * r) (Ψ x r) :=
        directSumLieEquiv_apply _ _ _
      rw [← h2]
      change _ = D (D.symm (transvectantSum K a b x)) r
      rw [LieModuleEquiv.apply_symm_apply]
    rw [hz, map_zero, transvectantSum, lieSum_apply] at h1
    exact h1
  have hb := Sl2.bijective_of_component_ne_zero (injective_sub_two_mul a b)
    (injective_sub_two_mul a b) le_rfl E' Ψ hΨ
  have hΨD : (transvectantSum K a b : _ → _) = D ∘ Ψ := by
    funext x
    change transvectantSum K a b x = D (D.symm (transvectantSum K a b x))
    rw [LieModuleEquiv.apply_symm_apply]
  rw [hΨD]
  exact D.toLinearEquiv.bijective.comp hb

variable (K) in
/-- The Clebsch–Gordan decomposition of binary forms by transvectants: the tensor product of the
spin `a/2` and spin `b/2` representations is the direct sum of the spin `(a + b)/2 - r`
representations, `r = 0, …, min a b`, as sl₂ modules. -/
noncomputable def tensorEquiv [CharZero K] (a b : ℕ) :
    SU2Rep K a ⊗[K] SU2Rep K b ≃ₗ⁅K, sl (Fin 2) K⁆
      ⨁ r : Fin (min a b + 1), SU2Rep K (a + b - 2 * r) :=
  lieModuleEquivOfBijective (transvectantSum K a b) (bijective_transvectantSum K a b)

@[simp] theorem tensorEquiv_apply [CharZero K] {a b : ℕ} (t : SU2Rep K a ⊗[K] SU2Rep K b) :
    tensorEquiv K a b t = transvectantSum K a b t := rfl

theorem transvectantSum_linearSubst {a b : ℕ} (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det = 1)
    (t : SU2Rep K a ⊗[K] SU2Rep K b) :
    transvectantSum K a b (TensorProduct.map (substRepresentation a g) (substRepresentation b g) t) =
      DirectSum.lmap (fun r : Fin (min a b + 1) => substRepresentation (a + b - 2 * r) g)
        (transvectantSum K a b t) := by
  induction t using TensorProduct.inductionOn with
  | tmul f h =>
    ext r : 1
    apply Subtype.ext
    rw [TensorProduct.map_tmul, transvectantSum_tmul, DirectSum.lmap_apply, transvectantSum_tmul,
      transvectantBilin_apply_coe, substRepresentation_apply_coe, substRepresentation_apply_coe,
      substRepresentation_apply_coe, transvectantBilin_apply_coe, transvectant_linearSubst, hg,
      one_pow, one_smul]
  | add t u ht hu => simp only [map_add, ht, hu]

variable (K) in
/-- The decomposition by transvectants as an equivalence of representations of the special linear
group. -/
noncomputable def tensorEquivSL [CharZero K] (a b : ℕ) :
    ((slRepresentation K a).tprod (slRepresentation K b)).Equiv
      (Representation.directSum fun r : Fin (min a b + 1) => slRepresentation K (a + b - 2 * r)) :=
  Representation.Equiv.mk (tensorEquiv K a b).toLinearEquiv fun g => LinearMap.ext fun t =>
    transvectantSum_linearSubst g.val g.property t

variable (K) in
/-- The decomposition by transvectants as an equivalence of representations of the special unitary
group. -/
noncomputable def tensorEquivSU [CharZero K] [StarRing K] (a b : ℕ) :
    ((representation K a).tprod (representation K b)).Equiv
      (Representation.directSum fun r : Fin (min a b + 1) => representation K (a + b - 2 * r)) :=
  Representation.Equiv.mk (tensorEquiv K a b).toLinearEquiv fun g => LinearMap.ext fun t =>
    transvectantSum_linearSubst g.val (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2 t

end Decomposition

end SU2Rep

namespace SO3Rep

section Decomposition

variable {K : Type*} [Field K] [CharZero K]

theorem le_add_of_lt_two_mul_min {l m r : ℕ} (hr : r < 2 * min l m + 1) : r ≤ l + m := by omega

theorem triangle_of_lt_two_mul_min {l m r : ℕ} (hr : r < 2 * min l m + 1) :
    Triangle l m (l + m - r) := by
  unfold Triangle
  omega

theorem injective_two_mul_sub (l m : ℕ) :
    Function.Injective fun r : Fin (2 * min l m + 1) => 2 * (l + m - r.val) := by
  intro r r' h
  have := r.isLt
  have := r'.isLt
  apply Fin.ext
  simp only at h
  omega

variable (i : K) (hi : i * i = -1)

include hi in
/-- Over a field of characteristic zero containing a square root of minus one, any family of
nonzero so(3)-equivariant bilinear maps `V_l × V_m → V_(l+m-r)`, `r = 0, …, 2 min l m`, assembles
into a bijection from `V_l ⊗ V_m` onto the direct sum of the `V_(l+m-r)`. -/
theorem bijective_lieSum {l m : ℕ}
    {f : ∀ r : Fin (2 * min l m + 1), SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K (l + m - r)}
    (hf : ∀ r, IsLieEquivariant (so (Fin 3) K) (f r)) (hf0 : ∀ r, f r ≠ 0) :
    Function.Bijective (lieSum fun r => (hf r).toLieModuleHom) := by
  let g : ∀ r : Fin (2 * min l m + 1),
      Sl2.V K (2 * l) →ₗ[K] Sl2.V K (2 * m) →ₗ[K] Sl2.V K (2 * (l + m - r)) := fun r =>
    ((asSl2Bilin i hi (f r)).compl₁₂ (equivV i hi l : Sl2.V K (2 * l) →ₗ[K] AsSl2 i hi l)
      (equivV i hi m : Sl2.V K (2 * m) →ₗ[K] AsSl2 i hi m)).compr₂
      ((equivV i hi (l + m - r)).symm : AsSl2 i hi (l + m - r) →ₗ[K] Sl2.V K (2 * (l + m - r)))
  have hg : ∀ r, IsLieEquivariant (sl (Fin 2) K) (g r) := fun r =>
    (isLieEquivariant_asSl2Bilin i hi (hf r)).compEquiv (equivV i hi l) (equivV i hi m)
      (equivV i hi (l + m - r)).symm
  have hg0 : ∀ r, g r ≠ 0 := fun r h => hf0 r ((compEquiv_eq_zero_iff (asSl2Bilin i hi (f r))
    (equivV i hi l) (equivV i hi m) (equivV i hi (l + m - r)).symm).mp h)
  let G := lieSum fun r => (hg r).toLieModuleHom
  obtain ⟨E⟩ := Sl2.tensor_equiv K (2 * l) (2 * m)
  have hG : ∀ r, ∃ x, G x r ≠ 0 := by
    intro r
    obtain ⟨u, v, huv⟩ : ∃ u v, g r u v ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hg0 r (LinearMap.ext₂ hall)
    exact ⟨u ⊗ₜ v, by rw [lieSum_apply, IsLieEquivariant.toLieModuleHom_tmul]; exact huv⟩
  have hGb := Sl2.bijective_of_component_ne_zero (c := fun r : Fin (min (2 * l) (2 * m) + 1) =>
      2 * l + 2 * m - 2 * r.val) (fun r r' h => by
        have := r.isLt
        have := r'.isLt
        apply Fin.ext
        simp only at h
        omega)
    (injective_two_mul_sub l m) (by simp only [Fintype.card_fin]; omega) E G hG
  let C : SO3Rep K l ⊗[K] SO3Rep K m ≃ₗ[K] Sl2.V K (2 * l) ⊗[K] Sl2.V K (2 * m) :=
    TensorProduct.congr ((toAsSl2 i hi l).trans (equivV i hi l).symm.toLinearEquiv)
      ((toAsSl2 i hi m).trans (equivV i hi m).symm.toLinearEquiv)
  let D : (⨁ r : Fin (2 * min l m + 1), Sl2.V K (2 * (l + m - r))) →ₗ[K]
      ⨁ r : Fin (2 * min l m + 1), SO3Rep K (l + m - r) :=
    DirectSum.lmap fun r =>
      ((equivV i hi (l + m - r)).toLinearEquiv.trans (toAsSl2 i hi (l + m - r)).symm :
        Sl2.V K (2 * (l + m - r)) →ₗ[K] SO3Rep K (l + m - r))
  have hD : Function.Bijective D := ⟨(DirectSum.lmap_injective _).mpr fun r =>
      ((equivV i hi (l + m - r)).toLinearEquiv.trans (toAsSl2 i hi (l + m - r)).symm).injective,
    (DirectSum.lmap_surjective _).mpr fun r =>
      ((equivV i hi (l + m - r)).toLinearEquiv.trans (toAsSl2 i hi (l + m - r)).symm).surjective⟩
  have heq : (lieSum fun r => (hf r).toLieModuleHom : _ → _) = D ∘ G ∘ C := by
    funext t
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      ext r : 1
      simp only [Function.comp_apply, C, TensorProduct.congr_tmul, D, DirectSum.lmap_apply, G,
        lieSum_apply, IsLieEquivariant.toLieModuleHom_tmul, g, LinearMap.compr₂_apply,
        LinearMap.compl₁₂_apply, LinearEquiv.trans_apply]
      change f r u v = (toAsSl2 i hi (l + m - r)).symm (equivV i hi (l + m - r)
        ((equivV i hi (l + m - r)).symm (asSl2Bilin i hi (f r)
          (equivV i hi l ((equivV i hi l).symm (toAsSl2 i hi l u)))
          (equivV i hi m ((equivV i hi m).symm (toAsSl2 i hi m v))))))
      rw [LieModuleEquiv.apply_symm_apply, LieModuleEquiv.apply_symm_apply,
        LieModuleEquiv.apply_symm_apply]
      rfl
    | add t u ht hu =>
      simp only [Function.comp_apply] at ht hu ⊢
      rw [map_add, ht, hu, map_add, map_add, map_add]
  rw [heq]
  exact hD.comp (hGb.comp C.bijective)

variable (K) in
/-- The rational Clebsch–Gordan tensor as a bilinear map `V_l × V_m → V_k` of harmonic polynomials
over a field of characteristic zero, in the rational bases of solid harmonics. -/
noncomputable def cgBilin (l m k : ℕ) : SO3Rep K l →ₗ[K] SO3Rep K m →ₗ[K] SO3Rep K k :=
  tensorBilin (basis K l) (basis K m) (basis K k) (castTensor K (clebschGordan l m k))

theorem isLieEquivariant_cgBilin (l m k : ℕ) : IsLieEquivariant (so (Fin 3) K) (cgBilin K l m k) :=
  (isEquivariantTensor_iff_tensorBilin _).mp
    (isEquivariantTensor_cast.mpr (clebschGordan_isEquivariant l m k))

theorem cgBilin_ne_zero {l m k : ℕ} (h : Triangle l m k) : cgBilin K l m k ≠ 0 := fun h0 =>
  castTensor_ne_zero ((clebschGordan_ne_zero_iff l m k).mpr h) ((tensorBilin_eq_zero_iff _).mp h0)

variable (K) in
/-- The rational Clebsch–Gordan tensors `V_l × V_m → V_(l+m-r)`, `r = 0, …, 2 min l m`, as one
so(3) map from the tensor product into the direct sum. -/
noncomputable def cgSum (l m : ℕ) :
    SO3Rep K l ⊗[K] SO3Rep K m →ₗ⁅K, so (Fin 3) K⁆
      ⨁ r : Fin (2 * min l m + 1), SO3Rep K (l + m - r) :=
  lieSum fun r => (isLieEquivariant_cgBilin l m (l + m - r)).toLieModuleHom

@[simp] theorem cgSum_tmul {l m : ℕ} (u : SO3Rep K l) (v : SO3Rep K m) (r : Fin (2 * min l m + 1)) :
    cgSum K l m (u ⊗ₜ v) r = cgBilin K l m (l + m - r) u v := by
  rw [cgSum, lieSum_apply, IsLieEquivariant.toLieModuleHom_tmul]

include hi in
theorem bijective_cgSum_of_mul_self (l m : ℕ) : Function.Bijective (cgSum K l m) :=
  bijective_lieSum i hi _ fun r => cgBilin_ne_zero (triangle_of_lt_two_mul_min r.isLt)

/-- The coordinates of the Clebsch–Gordan sum in the rational bases. -/
theorem repr_cgSum {l m : ℕ} (t : SO3Rep K l ⊗[K] SO3Rep K m) (r : Fin (2 * min l m + 1))
    (o : Fin (2 * (l + m - r) + 1)) :
    (basis K (l + m - r)).repr (cgSum K l m t r) o =
      ∑ p, ((basis K l).tensorProduct (basis K m)).repr t p *
        castTensor K (clebschGordan l m (l + m - r)) p.1 p.2 o := by
  conv_lhs => rw [← ((basis K l).tensorProduct (basis K m)).sum_repr t]
  rw [map_sum, DirectSum.sum_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, DirectSum.smul_apply, Basis.tensorProduct_apply, cgSum_tmul, cgBilin,
    tensorBilin_basis, map_smul, map_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'
    simp [ho']
  · simp

include hi in
variable (K) in
/-- Over a field of characteristic zero containing a square root of minus one, the Clebsch–Gordan
tensors give the decomposition `V_l ⊗ V_m ≅ ⊕ V_k`, `k = |l - m|, …, l + m`, of so(3) modules. -/
noncomputable def tensorEquivOfMulSelf (l m : ℕ) :
    SO3Rep K l ⊗[K] SO3Rep K m ≃ₗ⁅K, so (Fin 3) K⁆
      ⨁ r : Fin (2 * min l m + 1), SO3Rep K (l + m - r) :=
  lieModuleEquivOfBijective (cgSum K l m) (bijective_cgSum_of_mul_self i hi l m)

/-- Over the rationals the Clebsch–Gordan tensors assemble into an injective map: a rational
tensor in the kernel would give a complex one. -/
theorem injective_cgSum_rat (l m : ℕ) : Function.Injective (cgSum ℚ l m) := by
  have hC := (bijective_cgSum_of_mul_self (K := ℂ) Complex.I Complex.I_mul_I l m).1
  let b := (basis ℚ l).tensorProduct (basis ℚ m)
  let bC := (basis ℂ l).tensorProduct (basis ℂ m)
  suffices h0 : ∀ t, cgSum ℚ l m t = 0 → t = 0 by
    intro t₁ t₂ h
    exact sub_eq_zero.mp (h0 _ (by rw [map_sub, h, sub_self]))
  intro t ht
  have hc : ∀ (r : Fin (2 * min l m + 1)) o,
      ∑ p, b.repr t p * castTensor ℚ (clebschGordan l m (l + m - r)) p.1 p.2 o = 0 := by
    intro r o
    rw [← repr_cgSum, ht]
    simp
  let t' : SO3Rep ℂ l ⊗[ℂ] SO3Rep ℂ m :=
    bC.repr.symm (Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (b.repr t))
  have ht' : cgSum ℂ l m t' = 0 := by
    ext r : 1
    apply (basis ℂ (l + m - r)).repr.injective
    ext o
    rw [repr_cgSum]
    have h1 := congrArg (Rat.cast : ℚ → ℂ) (hc r o)
    simp only [t', bC, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, castTensor,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_id, Rat.cast_zero] at h1 ⊢
    rw [h1]
    simp
  have ht0 : t' = 0 := hC (ht'.trans (map_zero _).symm)
  have hc0 : b.repr t = 0 := by
    ext p
    have h1 := congrArg (fun x => bC.repr x p) ht0
    simp only [t', LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, map_zero,
      Finsupp.coe_zero, Pi.zero_apply, Rat.cast_eq_zero] at h1
    simpa using h1
  calc t = b.repr.symm (b.repr t) := (b.repr.symm_apply_apply t).symm
    _ = 0 := by rw [hc0, map_zero]

/-- Over the rationals the Clebsch–Gordan tensors assemble into a bijection from `V_l ⊗ V_m` onto
the direct sum of the `V_(l+m-r)`, `r = 0, …, 2 min l m`. -/
theorem bijective_cgSum_rat (l m : ℕ) : Function.Bijective (cgSum ℚ l m) := by
  refine ⟨injective_cgSum_rat l m, ?_⟩
  have hdim : finrank ℚ (SO3Rep ℚ l ⊗[ℚ] SO3Rep ℚ m) =
      finrank ℚ (⨁ r : Fin (2 * min l m + 1), SO3Rep ℚ (l + m - r)) := by
    have hb : Function.Bijective (cgSum ℂ l m).toLinearMap :=
      bijective_cgSum_of_mul_self Complex.I Complex.I_mul_I l m
    have hC := LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hb)
    rw [Module.finrank_tensorProduct, Module.finrank_directSum] at hC ⊢
    simp only [finrank_eq] at hC ⊢
    exact hC
  exact (bijective_of_injective_of_finrank_eq _ (injective_cgSum_rat l m) hdim).2

/-- The Clebsch–Gordan decomposition `V_l ⊗ V_m ≅ ⊕ V_k`, `k = |l - m|, …, l + m`, of the
so(3) modules of harmonic polynomials over the rationals, given by the rational Clebsch–Gordan
tensors. -/
noncomputable def tensorEquiv (l m : ℕ) :
    SO3Rep ℚ l ⊗[ℚ] SO3Rep ℚ m ≃ₗ⁅ℚ, so (Fin 3) ℚ⁆
      ⨁ r : Fin (2 * min l m + 1), SO3Rep ℚ (l + m - r) :=
  lieModuleEquivOfBijective (cgSum ℚ l m) (bijective_cgSum_rat l m)

@[simp] theorem tensorEquiv_tmul (l m : ℕ) (u : SO3Rep ℚ l) (v : SO3Rep ℚ m)
    (r : Fin (2 * min l m + 1)) :
    tensorEquiv l m (u ⊗ₜ v) r = cgBilin ℚ l m (l + m - r) u v :=
  cgSum_tmul u v r

end Decomposition

end SO3Rep

end OpenTanuki.RepresentationTheory
