import OpenTanuki.RepresentationTheory.Sl2
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-! Primitive vectors and the classification of finite-dimensional irreducible sl₂ modules in
characteristic zero. -/

namespace OpenTanuki.RepresentationTheory.Sl2

open scoped Matrix TensorProduct
open LieModule Module
open LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

section Primitive

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

omit [CharZero K] in
private theorem one_tmul_injective (A W : Type*) [Field A] [Algebra K A]
    [AddCommGroup W] [Module K W] : Function.Injective (fun w : W => (1 : A) ⊗ₜ[K] w) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := W)
    (Algebra.linearMap K A) (RingHom.injective (algebraMap K A))
  intro x y hxy
  apply (TensorProduct.lid K W).symm.injective
  apply h
  simpa using hxy

/-- Every nonzero finite-dimensional module for an sl₂ triple has a primitive vector of integral
highest weight, over any field of characteristic zero. -/
theorem exists_primitive [Nontrivial M] [FiniteDimensional K M] {h e f : L}
    (t : IsSl2Triple h e f) : ∃ (n : ℕ) (v : M), t.HasPrimitiveVectorWith v (n : K) := by
  let A := AlgebraicClosure K
  let _ : Nontrivial (A ⊗[K] M) := (one_tmul_injective (K := K) A M).nontrivial
  have tA : IsSl2Triple ((1 : A) ⊗ₜ[K] h) ((1 : A) ⊗ₜ[K] e) ((1 : A) ⊗ₜ[K] f) :=
    { h_ne_zero := fun hz => t.h_ne_zero (one_tmul_injective (K := K) A L (by simpa using hz))
      lie_e_f := by simp [t.lie_e_f]
      lie_h_e_nsmul := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, t.lie_h_e_nsmul]
        exact map_nsmul (TensorProduct.mk K A L 1) 2 e
      lie_h_f_nsmul := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, t.lie_h_f_nsmul]
        change TensorProduct.mk K A L 1 (-(2 • f)) = -(2 • TensorProduct.mk K A L 1 f)
        simp only [map_neg, map_nsmul] }
  obtain ⟨μ, w, hw, pw⟩ := tA.exists_hasPrimitiveVectorWith (R := A) (M := A ⊗[K] M)
  obtain ⟨n, rfl⟩ := pw.exists_nat
  let E := toEnd K L M e
  let D := toEnd K L M h - (n : K) • (1 : Module.End K M)
  let T := E.prod D
  have he : E.baseChange A w = 0 := by
    dsimp only [E]
    rw [← LieModule.toEnd_baseChange, LieModule.toEnd_apply_apply]
    exact pw.lie_e
  have hd : D.baseChange A w = 0 := by
    dsimp only [D]
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_one,
      ← LieModule.toEnd_baseChange, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, LieModule.toEnd_apply_apply, pw.lie_h]
    simp only [Nat.cast_smul_eq_nsmul, sub_self]
  have hp (u : A ⊗[K] M) :
      TensorProduct.prodRight K A A M M (T.baseChange A u) =
        (E.baseChange A u, D.baseChange A u) := by
    induction u using TensorProduct.inductionOn with
    | tmul a v => simp [T]
    | add u v hu hv => simp [map_add, hu, hv]
  have hot : T.baseChange A w = 0 := by
    apply (TensorProduct.prodRight K A A M M).injective
    simpa only [map_zero, he, hd, Prod.zero_eq_mk] using hp w
  by_contra hnone
  have hT : Function.Injective T := LinearMap.ker_eq_bot.mp <| by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv'
    change T v = 0 at hv
    have hE : E v = 0 := congrArg Prod.fst hv
    have hD : D v = 0 := congrArg Prod.snd hv
    change ⁅h, v⁆ - (n : K) • v = 0 at hD
    exact hnone ⟨n, v, ⟨hv', sub_eq_zero.mp hD, hE⟩⟩
  apply hw
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := A) T hT
  rw [map_zero]
  exact hot

end Primitive

section Classification

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

local notation "𝔰𝔩₂" => sl (Fin 2)

variable [LieRingModule (𝔰𝔩₂ K) M] [LieModule K (𝔰𝔩₂ K) M] {n : ℕ} {v : M}

/-- The j-th divided power of the lowering operator on a vector. -/
noncomputable def dividedPower (v : M) (j : ℕ) : M :=
  (j.factorial : K)⁻¹ • (toEnd K (𝔰𝔩₂ K) M (f K) ^ j) v

omit [CharZero K] in
@[simp] theorem dividedPower_zero (v : M) : dividedPower (K := K) v 0 = v := by
  simp [dividedPower]

section PrimitiveString

variable (P : (isSl2Triple K).HasPrimitiveVectorWith v (n : K))
include P

omit [CharZero K] in
private theorem lie_h_dividedPower (j : ℕ) :
    ⁅h K, dividedPower (K := K) v j⁆ = ((n : K) - 2 * j) • dividedPower (K := K) v j := by
  simp only [dividedPower, lie_smul, P.lie_h_pow_toEnd_f, smul_smul]
  rw [mul_comm (j.factorial : K)⁻¹]

private theorem lie_e_dividedPower_succ (j : ℕ) :
    ⁅e K, dividedPower (K := K) v (j + 1)⁆ = ((n : K) - j) • dividedPower (K := K) v j := by
  simp only [dividedPower, lie_smul, P.lie_e_pow_succ_toEnd_f, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, smul_smul]
  congr 1
  have hj : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  have hf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

private theorem lie_f_dividedPower (j : ℕ) :
    ⁅f K, dividedPower (K := K) v j⁆ = ((j : K) + 1) • dividedPower (K := K) v (j + 1) := by
  simp only [dividedPower, lie_smul, P.lie_f_pow_toEnd_f, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, smul_smul]
  congr 1
  have hj : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  have hf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

private theorem dividedPower_succ_eq_zero [FiniteDimensional K M] :
    dividedPower (K := K) v (n + 1) = 0 := by
  rw [dividedPower, P.pow_toEnd_f_eq_zero_of_eq_nat rfl, smul_zero]

/-- The intertwiner from the highest-weight module that sends its first basis vector to a primitive
vector of the same weight. -/
noncomputable def primitiveLift [FiniteDimensional K M] : V K n →ₗ⁅K,(𝔰𝔩₂ K)⁆ M := by
  let b := dividedPowerBasis K n
  let φ := b.constr K fun j => dividedPower (K := K) v j.val
  have hφ (j : Fin (n + 1)) : φ (dividedPowerBasis K n j) = dividedPower (K := K) v j.val :=
    b.constr_basis _ _ _
  refine ⟨φ, fun {x w} => map_lie_of_bases (basis K) b φ ?_ x w⟩
  intro i j
  change φ ⁅basis K i, dividedPowerBasis K n j⁆ = ⁅basis K i, φ (dividedPowerBasis K n j)⁆
  fin_cases i
  · change φ ⁅basis K 0, dividedPowerBasis K n j⁆ = ⁅basis K 0, φ (dividedPowerBasis K n j)⁆
    rw [basis_zero]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [lie_e_basis_zero, map_zero, hφ, Fin.val_zero, dividedPower_zero, P.lie_e]
    · rw [lie_e_basis_succ, map_smul, hφ, hφ, Fin.val_castSucc, Fin.val_succ,
        lie_e_dividedPower_succ P]
  · change φ ⁅basis K 1, dividedPowerBasis K n j⁆ = ⁅basis K 1, φ (dividedPowerBasis K n j)⁆
    rw [basis_one]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [lie_f_basis_last, map_zero, hφ, Fin.val_last, lie_f_dividedPower P,
        dividedPower_succ_eq_zero P, smul_zero]
    · rw [lie_f_basis_castSucc, map_smul, hφ, hφ, Fin.val_castSucc, Fin.val_succ,
        lie_f_dividedPower P]
  · change φ ⁅basis K 2, dividedPowerBasis K n j⁆ = ⁅basis K 2, φ (dividedPowerBasis K n j)⁆
    rw [basis_two, lie_h_basis, map_smul, hφ, lie_h_dividedPower P]

@[simp] theorem primitiveLift_apply [FiniteDimensional K M] (j : Fin (n + 1)) :
    primitiveLift P (dividedPowerBasis K n j) = dividedPower (K := K) v j.val :=
  (dividedPowerBasis K n).constr_basis _ _ _

/-- The string through a primitive vector is a copy of the highest-weight module. -/
theorem injective_primitiveLift [FiniteDimensional K M] : Function.Injective (primitiveLift P) := by
  apply (dividedPowerBasis K n).injective_constr_of_linearIndependent
  apply (toEnd K (𝔰𝔩₂ K) M (h K)).eigenvectors_linearIndependent'
    (fun j : Fin (n + 1) => (n : K) - 2 * j.val)
  · intro i j hij
    apply Fin.ext
    apply Nat.cast_injective (R := K)
    exact mul_left_cancel₀ (two_ne_zero' K) (sub_right_inj.mp hij)
  · intro j
    refine ⟨Module.End.mem_eigenspace_iff.mpr (lie_h_dividedPower P j.val), ?_⟩
    exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (P.pow_toEnd_f_ne_zero_of_eq_nat rfl (Nat.lt_succ_iff.mp j.isLt))

end PrimitiveString

/-- An irreducible finite-dimensional sl₂ module is isomorphic to exactly one highest-weight
module. -/
theorem existsUnique_equiv_highestWeight [FiniteDimensional K M] [LieModule.IsIrreducible K (𝔰𝔩₂ K) M] :
    ∃! n : ℕ, Nonempty (V K n ≃ₗ⁅K,(𝔰𝔩₂ K)⁆ M) := by
  let _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (𝔰𝔩₂ K) M
  obtain ⟨n, v, P⟩ := exists_primitive (isSl2Triple K) (M := M) (K := K)
  let φ := primitiveLift P
  have hr : φ.range = ⊤ := by
    apply (IsSimpleOrder.eq_bot_or_eq_top φ.range).resolve_left
    intro hbot
    have hv : v ∈ φ.range := ⟨dividedPowerBasis K n 0, by
      change primitiveLift P (dividedPowerBasis K n 0) = v
      rw [primitiveLift_apply, Fin.val_zero, dividedPower_zero]⟩
    exact P.ne_zero (by simpa [hbot] using hv)
  let φlin : V K n ≃ₗ[K] M := LinearEquiv.ofBijective φ.toLinearMap
    ⟨injective_primitiveLift P, (LieModuleHom.range_eq_top φ).mp hr⟩
  let φeq : V K n ≃ₗ⁅K,(𝔰𝔩₂ K)⁆ M := { φlin with map_lie' := φ.map_lie' }
  refine ⟨n, ⟨φeq⟩, ?_⟩
  rintro m ⟨ψ⟩
  have hdim (j : ℕ) : finrank K (V K j) = j + 1 := by
    simp [finrank_eq_card_basis (dividedPowerBasis K j)]
  have h := ψ.toLinearEquiv.finrank_eq.trans φlin.finrank_eq.symm
  simpa [hdim] using h

/-- Every highest-weight module is irreducible in characteristic zero. -/
theorem isIrreducible_highestWeight (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LieModule.IsIrreducible K (sl (Fin 2) K) (V K n) := by
  apply LieModule.IsIrreducible.mk
  intro N hN
  let _ : FiniteDimensional K (V K n) := (dividedPowerBasis K n).finiteDimensional_of_finite
  let _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K (sl (Fin 2) K) (V K n)).2 hN
  obtain ⟨m, v, P⟩ := exists_primitive (isSl2Triple K) (M := N) (K := K)
  have hE : ⁅e K, (v : V K n)⁆ = 0 := congrArg Subtype.val P.lie_e
  rw [lie_apply, highestWeight_e] at hE
  let c : K := v.val 0
  have hsv : v.val = c • dividedPowerBasis K n 0 := by
    rw [dividedPowerBasis_apply]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change c = c * (Pi.single 0 1 : Fin (n + 1) → K) 0
      simp
    · have hrow := raising_mulVec_apply K n (v.val : Fin (n + 1) → K) i.castSucc
      rw [dite_eq_left (show i.castSucc.val < n from i.isLt)] at hrow
      have hi : ((n : K) - i.val) * v.val i.succ = 0 := hrow.symm.trans (congrFun hE i.castSucc)
      have hn : (n : K) - i.val ≠ 0 := sub_ne_zero.mpr fun q =>
        (Nat.ne_of_gt i.isLt) (Nat.cast_injective (R := K) q)
      have hv := (mul_eq_zero.mp hi).resolve_left hn
      change v.val i.succ = c * (Pi.single 0 1 : Fin (n + 1) → K) i.succ
      simp [hv]
  have hc : c ≠ 0 := by
    intro hz
    apply P.ne_zero
    apply Subtype.ext
    change v.val = (0 : V K n)
    rw [hsv, hz, zero_smul]
  have hz : dividedPowerBasis K n 0 ∈ N := by
    have hmem := N.smul_mem c⁻¹ v.property
    change dividedPowerBasis K n 0 ∈ N.toSubmodule
    rwa [hsv, smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
  have hb (j : Fin (n + 1)) : dividedPowerBasis K n j ∈ N := by
    induction j using Fin.induction with
    | zero => exact hz
    | succ i hi =>
      have hm := N.lie_mem (x := f K) hi
      rw [lie_f_basis_castSucc] at hm
      have hn : (i.val : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
      change dividedPowerBasis K n i.succ ∈ N.toSubmodule
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using N.smul_mem ((i.val : K) + 1)⁻¹ hm
  apply top_le_iff.mp
  change (⊤ : Submodule K (V K n)) ≤ N.toSubmodule
  rw [← (dividedPowerBasis K n).span_eq]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)

end Classification

end OpenTanuki.RepresentationTheory.Sl2
