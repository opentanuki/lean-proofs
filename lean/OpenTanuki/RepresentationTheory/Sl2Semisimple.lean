import OpenTanuki.RepresentationTheory.Sl2Classify
import Mathlib.Algebra.Lie.Quotient
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing

/-! The sl₂ Casimir and complete reducibility in characteristic zero. -/

namespace OpenTanuki.RepresentationTheory.Sl2

open LieAlgebra.SpecialLinear LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

local notation "𝔰𝔩₂" => sl (Fin 2)

variable [LieRingModule (𝔰𝔩₂ K) M] [LieModule K (𝔰𝔩₂ K) M] [LieRingModule (𝔰𝔩₂ K) N] [LieModule K (𝔰𝔩₂ K) N]

section Casimir

variable (K M)

local notation "E" => toEnd K (𝔰𝔩₂ K) M (e K)
local notation "F" => toEnd K (𝔰𝔩₂ K) M (f K)
local notation "H" => toEnd K (𝔰𝔩₂ K) M (h K)

/-- The Casimir endomorphism `H² + 2H + 4FE` in an sl₂ module. -/
def casimir : Module.End K M := H * H + (2 : ℕ) • H + (4 : ℕ) • (F * E)

theorem casimir_apply (v : M) :
    casimir K M v = ⁅h K, ⁅h K, v⁆⁆ + (2 : ℕ) • ⁅h K, v⁆ + (4 : ℕ) • ⁅f K, ⁅e K, v⁆⁆ := by
  change LinearMap.evalAddMonoidHom v (casimir K M) = _
  simp only [casimir, map_add, map_nsmul, LinearMap.evalAddMonoidHom_apply,
    Module.End.mul_apply, LieModule.toEnd_apply_apply]

private theorem end_relations :
    E * H = H * E - 2 * E ∧ H * F = F * H - 2 * F ∧ E * F = F * E + H := by
  have a := (toEnd K (𝔰𝔩₂ K) M).map_lie (h K) (e K)
  have b := (toEnd K (𝔰𝔩₂ K) M).map_lie (h K) (f K)
  have c := (toEnd K (𝔰𝔩₂ K) M).map_lie (e K) (f K)
  rw [(isSl2Triple K).lie_h_e_nsmul, map_nsmul, LieRing.of_associative_ring_bracket, nsmul_eq_mul] at a
  rw [(isSl2Triple K).lie_h_f_nsmul, map_neg, map_nsmul, LieRing.of_associative_ring_bracket,
    nsmul_eq_mul] at b
  simp only [Nat.cast_ofNat] at a b
  rw [lie_e_f, LieRing.of_associative_ring_bracket] at c
  refine ⟨?_, ?_, ?_⟩
  · rw [a]
    abel
  · calc
      H * F = F * H + (H * F - F * H) := by abel
      _ = F * H - 2 * F := by rw [← b]; abel
  · calc
      E * F = F * E + (E * F - F * E) := by abel
      _ = F * E + H := by rw [c]

private theorem commute_casimir_raising {A : Type*} [Ring A] (e₀ f₀ h₀ : A)
    (heh : e₀ * h₀ = h₀ * e₀ - 2 * e₀) (hef : e₀ * f₀ = f₀ * e₀ + h₀) :
    Commute e₀ (h₀ * h₀ + 2 * h₀ + 4 * (f₀ * e₀)) := by
  calc
    e₀ * (h₀ * h₀ + 2 * h₀ + 4 * (f₀ * e₀)) = e₀ * h₀ * h₀ + 2 * (e₀ * h₀) + 4 * (e₀ * f₀) * e₀ := by
      noncomm_ring
    _ = (h₀ * e₀ - 2 * e₀) * h₀ + 2 * (e₀ * h₀) + 4 * (f₀ * e₀ + h₀) * e₀ :=
      congrArg₂ (fun x y => x * h₀ + 2 * (e₀ * h₀) + 4 * y * e₀) heh hef
    _ = h₀ * (e₀ * h₀) + 4 * (f₀ * e₀ + h₀) * e₀ := by noncomm_ring
    _ = (h₀ * h₀ + 2 * h₀ + 4 * (f₀ * e₀)) * e₀ := by
      rw [heh]
      noncomm_ring

/-- The Casimir commutes with the action of every element of sl₂. -/
theorem commute_casimir (x : (𝔰𝔩₂ K)) : Commute (toEnd K (𝔰𝔩₂ K) M x) (casimir K M) := by
  obtain ⟨heh, hhf, hef⟩ := end_relations K M
  have he : Commute E (casimir K M) := by
    simpa only [casimir, nsmul_eq_mul, Nat.cast_ofNat] using commute_casimir_raising E F H heh hef
  have hf : Commute F (casimir K M) := by
    have hfh : F * (-H) = (-H) * F - 2 * F := by
      rw [mul_neg, neg_mul, hhf]
      noncomm_ring
    have hfe : F * E = E * F + (-H) := by rw [hef]; abel
    have ha : (-H) * (-H) + 2 * (-H) + 4 * (E * F) = casimir K M := by
      rw [hef, casimir]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      noncomm_ring
    rw [← ha]
    exact commute_casimir_raising F E (-H) hfh hfe
  have hh : Commute H (casimir K M) := by
    have hhe : H * E = E * H + 2 * E := by rw [heh]; abel
    have hfe : Commute H (F * E) := by
      calc
        H * (F * E) = (F * H - 2 * F) * E := by rw [← mul_assoc, hhf]
        _ = F * (H * E) - 2 * (F * E) := by noncomm_ring
        _ = (F * E) * H := by rw [hhe]; noncomm_ring
    change H * casimir K M = casimir K M * H
    simp only [casimir, nsmul_eq_mul, Nat.cast_ofNat]
    calc
      H * (H * H + 2 * H + 4 * (F * E)) = H * H * H + 2 * (H * H) + 4 * (H * (F * E)) := by
        noncomm_ring
      _ = (H * H + 2 * H + 4 * (F * E)) * H := by
        rw [hfe.eq]
        noncomm_ring
  have hs (r : K) {T : Module.End K M} (ht : Commute T (casimir K M)) :
      Commute (r • T) (casimir K M) := by
    rw [Algebra.smul_def]
    have hc : Commute (algebraMap K (Module.End K M) r) (casimir K M) := Algebra.commutes _ _
    exact hc.mul_left ht
  rw [eq_smul_generators K x]
  simp only [map_add, map_smul]
  exact (((hs _ he).add_left (hs _ hf)).add_left (hs _ hh))

end Casimir

/-- A morphism of sl₂ modules commutes with all powers of the Casimir. -/
theorem map_casimir_pow (φ : M →ₗ⁅K,(𝔰𝔩₂ K)⁆ N) (r : ℕ) (v : M) :
    φ ((casimir K M ^ r) v) = (casimir K N ^ r) (φ v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    simp only [casimir_apply, map_add, map_nsmul, LieModuleHom.map_lie, ih]

section TrivialBlock

variable [CharZero K]

omit [CharZero K] in
private theorem lie_zero_of_generators (v : M)
    (he : ⁅e K, v⁆ = 0) (hf : ⁅f K, v⁆ = 0) (hh : ⁅h K, v⁆ = 0) (x : (𝔰𝔩₂ K)) : ⁅x, v⁆ = 0 := by
  rw [eq_smul_generators K x]
  simp only [add_lie, smul_lie, he, hf, hh, smul_zero, add_zero]

omit [CharZero K] in
private theorem casimir_pow_primitive {v : M} {m : ℕ}
    (P : (isSl2Triple K).HasPrimitiveVectorWith v (m : K)) (r : ℕ) :
    (casimir K M ^ r) v = ((m : K) * ((m : K) + 2)) ^ r • v := by
  have hc : casimir K M v = ((m : K) * ((m : K) + 2)) • v := by
    rw [casimir_apply, P.lie_e, lie_zero, nsmul_zero, add_zero]
    simp only [P.lie_h, lie_smul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, smul_smul, ← add_smul]
    congr 1
    ring
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, hc, smul_smul, pow_succ]

/-- A finite-dimensional sl₂ module on which the Casimir is nilpotent has trivial action. -/
theorem isTrivial_of_casimir_nilpotent [FiniteDimensional K M] (hC : IsNilpotent (casimir K M)) :
    LieModule.IsTrivial (𝔰𝔩₂ K) M := by
  generalize hdim : finrank K M = d
  induction d using Nat.strongRecOn generalizing M with
  | ind d ih =>
    by_cases hd : d = 0
    · have hsub := Module.finrank_zero_iff.mp (hdim.trans hd)
      exact ⟨fun _ _ => hsub.elim _ _⟩
    let _ : Nontrivial M := Module.finrank_pos_iff.mp (hdim.symm ▸ Nat.pos_of_ne_zero hd)
    obtain ⟨m, v, P⟩ := exists_primitive (isSl2Triple K) (M := M) (K := K)
    obtain ⟨r, hr⟩ := hC
    have hpow : (((m : K) * ((m : K) + 2)) ^ r) • v = 0 := by
      rw [← casimir_pow_primitive P, hr]
      rfl
    have hm2 : (m : K) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
    have hm : m = 0 := Nat.cast_eq_zero.mp <| (mul_eq_zero.mp <|
      eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow).resolve_right P.ne_zero)).resolve_right hm2
    subst m
    have hf : ⁅f K, v⁆ = 0 := by
      simpa using P.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) rfl
    have hh : ⁅h K, v⁆ = 0 := by simpa using P.lie_h
    have hv (x : (𝔰𝔩₂ K)) : ⁅x, v⁆ = 0 := lie_zero_of_generators v P.lie_e hf hh x
    let U : LieSubmodule K (𝔰𝔩₂ K) M :=
      { Submodule.span K {v} with
        lie_mem := fun {x y} hy => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [lie_smul, hv, smul_zero]
          exact Submodule.zero_mem (Submodule.span K {v}) }
    have hU (x : (𝔰𝔩₂ K)) (w : M) (hw : w ∈ U) : ⁅x, w⁆ = 0 := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [lie_smul, hv, smul_zero]
    let q := LieSubmodule.Quotient.mk' U
    let _ : FiniteDimensional K (M ⧸ U) := Module.Finite.of_surjective q.toLinearMap
      (LieSubmodule.Quotient.surjective_mk' U)
    have hQ : IsNilpotent (casimir K (M ⧸ U)) := ⟨r, by
      ext z
      obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' U z
      change (casimir K (M ⧸ U) ^ r) (q w) = 0
      rw [← map_casimir_pow q, hr, LinearMap.zero_apply, map_zero]⟩
    have hmem : v ∈ U := Submodule.subset_span (Set.mem_singleton v)
    let _ : Nontrivial U := ⟨⟨⟨v, hmem⟩, 0, fun eq => P.ne_zero (congrArg Subtype.val eq)⟩⟩
    have hpos : 0 < finrank K U := Module.finrank_pos
    have hdQ : finrank K (M ⧸ U) < d := by
      have hs := U.toSubmodule.finrank_quotient_add_finrank
      change finrank K (M ⧸ U) + finrank K U = finrank K M at hs
      omega
    let _ : LieModule.IsTrivial (𝔰𝔩₂ K) (M ⧸ U) := ih _ hdQ hQ rfl
    have hmemLie (x : (𝔰𝔩₂ K)) (w : M) : ⁅x, w⁆ ∈ U :=
      (LieSubmodule.Quotient.mk_eq_zero U).mp (by rw [LieModuleHom.map_lie, trivial_lie_zero])
    have hxy (x y : (𝔰𝔩₂ K)) (w : M) : ⁅⁅x, y⁆, w⁆ = 0 := by
      rw [lie_lie, hU _ _ (hmemLie _ _), hU _ _ (hmemLie _ _), sub_zero]
    refine ⟨fun x w => lie_zero_of_generators w ?_ ?_ ?_ x⟩
    · have he := hxy (h K) (e K) w
      rw [lie_h_e, smul_lie] at he
      exact (smul_eq_zero.mp he).resolve_left (two_ne_zero' K)
    · have hf := hxy (h K) (f K) w
      rw [lie_h_f, neg_lie, neg_eq_zero, smul_lie] at hf
      exact (smul_eq_zero.mp hf).resolve_left (two_ne_zero' K)
    · simpa only [lie_e_f] using hxy (e K) (f K) w

end TrivialBlock

section CompleteReducibility

variable [CharZero K] [FiniteDimensional K M]

private theorem exists_trivial_preimage
    (p : M →ₗ⁅K, (𝔰𝔩₂ K)⁆ TrivialLieModule K (𝔰𝔩₂ K) K) (w : M) :
    ∃ v : M, p v = p w ∧ ∀ x : (𝔰𝔩₂ K), ⁅x, v⁆ = 0 := by
  let T := casimir K M
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp T.eventually_isCompl_ker_pow_range_pow
  let s := r + 1
  have hcompl := hr s (Nat.le_succ r)
  let P : M →ₗ⁅K, (𝔰𝔩₂ K)⁆ M :=
    { (T ^ s) with
      map_lie' := fun {x v} =>
        congrArg (fun A : Module.End K M => A v) ((commute_casimir K M x).pow_right s).symm.eq }
  let U := P.ker
  have hnil : IsNilpotent (casimir K U) := ⟨s, by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change U.incl ((casimir K U ^ s) v) = 0
    rw [map_casimir_pow U.incl]
    exact v.property⟩
  let _ : FiniteDimensional K U := Module.Finite.of_injective U.incl.toLinearMap Subtype.val_injective
  let _ : LieModule.IsTrivial (𝔰𝔩₂ K) U := isTrivial_of_casimir_nilpotent hnil
  have hw : w ∈ LinearMap.ker (T ^ s) ⊔ LinearMap.range (T ^ s) := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨v, hv, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
  refine ⟨v, ?_, ?_⟩
  · have hzero : casimir K (TrivialLieModule K (𝔰𝔩₂ K) K) = 0 := by
      apply LinearMap.ext
      intro x
      simp [casimir_apply, trivial_lie_zero]
    change p v = p (v + (casimir K M ^ (r + 1)) z)
    rw [map_add, map_casimir_pow, hzero, zero_pow (Nat.succ_ne_zero _), LinearMap.zero_apply, add_zero]
  · intro x
    exact congrArg Subtype.val (trivial_lie_zero (𝔰𝔩₂ K) U x (⟨v, hv⟩ : U))

/-- Every Lie submodule of a finite-dimensional sl₂ module is the image of a Lie-module retraction. -/
theorem exists_retraction (U : LieSubmodule K (𝔰𝔩₂ K) M) :
    ∃ p : M →ₗ⁅K, (𝔰𝔩₂ K)⁆ U, ∀ u : U, p u = u := by
  by_cases hU : Subsingleton U
  · exact ⟨0, fun u => hU.elim _ u⟩
  let _ : Nontrivial U := not_subsingleton_iff_nontrivial.mp hU
  let _ : FiniteDimensional K U := Module.Finite.of_injective U.incl.toLinearMap Subtype.val_injective
  let Rstr : (M →ₗ[K] U) →ₗ⁅K, (𝔰𝔩₂ K)⁆ Module.End K U :=
    { (LinearMap.llcomp K U M U).flip U.incl.toLinearMap with
      map_lie' := fun {x a} => by ext u; rfl }
  have hScalar (x : (𝔰𝔩₂ K)) (a : Module.End K U)
      (ha : a ∈ Submodule.span K {(LinearMap.id : Module.End K U)}) : ⁅x, a⁆ = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    ext u
    simp [LieHom.lie_apply]
  let A : LieSubmodule K (𝔰𝔩₂ K) (Module.End K U) :=
    { Submodule.span K {(LinearMap.id : Module.End K U)} with
      lie_mem := fun {x a} ha => (hScalar x a ha).symm ▸ Submodule.zero_mem _ }
  let W := A.comap Rstr
  let p : W →ₗ⁅K, (𝔰𝔩₂ K)⁆ TrivialLieModule K (𝔰𝔩₂ K) K :=
    { (TrivialLieModule.equiv K (𝔰𝔩₂ K) K).symm.toLinearMap.comp
        ((LinearMap.trace K U).comp (Rstr.toLinearMap.comp W.incl.toLinearMap)) with
      map_lie' := fun {x a} => by
        change LinearMap.trace K U (Rstr ⁅x, a.val⁆) = 0
        have hA := hScalar x (Rstr a.val) a.property
        rw [LieModuleHom.map_lie, hA, map_zero] }
  obtain ⟨p₀, hp₀⟩ := U.incl.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have h0 : Rstr p₀ = LinearMap.id := hp₀
  let w₀ : W := ⟨p₀, by
    change Rstr p₀ ∈ A
    rw [h0]
    exact Submodule.subset_span (Set.mem_singleton _)⟩
  obtain ⟨w, hw0, hw⟩ := exists_trivial_preimage p w₀
  have hscalar : Rstr w.val ∈ Submodule.span K {(LinearMap.id : Module.End K U)} := w.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hscalar
  change LinearMap.trace K U (Rstr w.val) = LinearMap.trace K U (Rstr p₀) at hw0
  rw [← hc, h0, map_smul, LinearMap.trace_id, smul_eq_mul] at hw0
  have hn : (finrank K U : K) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := U)).ne'
  have hc1 : c = 1 := mul_right_cancel₀ hn (hw0.trans (one_mul _).symm)
  have hid : Rstr w.val = LinearMap.id := by rw [← hc, hc1, one_smul]
  refine ⟨{ w.val with map_lie' := ?_ }, fun u => DFunLike.congr_fun hid u⟩
  intro x v
  have hv := congrArg (fun a : W => a.val v) (hw x)
  change ⁅x, w.val v⁆ - w.val ⁅x, v⁆ = 0 at hv
  exact (sub_eq_zero.mp hv).symm

/-- Weyl's theorem for sl₂ over any field of characteristic zero. -/
theorem exists_isCompl (U : LieSubmodule K (𝔰𝔩₂ K) M) :
    ∃ W : LieSubmodule K (𝔰𝔩₂ K) M, IsCompl U W := by
  obtain ⟨p, hp⟩ := exists_retraction U
  refine ⟨p.ker, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply le_antisymm _ bot_le
    intro v hv
    have hU : v ∈ U := hv.1
    have hpv : p v = 0 := hv.2
    exact (LieSubmodule.mem_bot (R := K) (L := 𝔰𝔩₂ K) v).mpr
      (congrArg Subtype.val ((hp ⟨v, hU⟩).symm.trans hpv))
  · apply top_le_iff.mp
    intro v _
    have hv : v - (p v : M) ∈ p.ker := by
      change p (v - (p v : M)) = 0
      rw [map_sub, hp, sub_self]
    have hleft : U ≤ U ⊔ p.ker := le_sup_left
    have hright : p.ker ≤ U ⊔ p.ker := le_sup_right
    have hmem : (p v : M) + (v - (p v : M)) ∈ U ⊔ p.ker :=
      (U ⊔ p.ker).add_mem (hleft (p v).property) (hright hv)
    convert hmem using 1
    abel

end CompleteReducibility

end OpenTanuki.RepresentationTheory.Sl2
