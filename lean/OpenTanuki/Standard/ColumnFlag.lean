import OpenTanuki.Bilinear.Separation
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! A flag of column spaces controls separation for a decomposition of composition of
linear maps. Each step uses a shared row functional, and the final step uses a dimension
bound on the remaining output subspace. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {X Y U : Type*}
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [AddCommGroup U] [Module F U]

/-- The space of linear maps that vanish on a given subspace of their domain. -/
def mapsVanishingOn (Q : Submodule F X) : Submodule F (X →ₗ[F] Y) :=
  LinearMap.ker ((LinearMap.llcomp F Q X Y).flip Q.subtype)

theorem mem_mapsVanishingOn {Q : Submodule F X} {a : X →ₗ[F] Y} :
    a ∈ mapsVanishingOn Q ↔ ∀ x ∈ Q, a x = 0 := by
  rw [mapsVanishingOn, LinearMap.mem_ker, LinearMap.ext_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

theorem mapsVanishingOn_sup_singleton {Q : Submodule F X} {v : X} {a : X →ₗ[F] Y} :
    a ∈ mapsVanishingOn (Q ⊔ F ∙ v) ↔ a ∈ mapsVanishingOn Q ∧ a v = 0 := by
  simp only [mem_mapsVanishingOn, ← LinearMap.mem_ker, ← IsConcreteLE.le_iff, sup_le_iff,
    Submodule.span_singleton_le_iff_mem]

/-- Evaluation at a vector outside the vanishing subspace is surjective. -/
theorem exists_mapVanishingOn_eval (Q : Submodule F X) {v : X} (hv : v ∉ Q) (y : Y) :
    ∃ b : X →ₗ[F] Y, b ∈ mapsVanishingOn Q ∧ b v = y := by
  obtain ⟨φ, hφ, hQ⟩ := Q.exists_dual_map_eq_bot_of_notMem hv inferInstance
  refine ⟨((φ v)⁻¹ • φ).smulRight y, mem_mapsVanishingOn.mpr fun x hx => ?_, ?_⟩
  · have hz : φ x ∈ Q.map φ := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hQ, Submodule.mem_bot] at hz
    simp [hz]
  · simp [inv_mul_cancel₀ hφ]

/-- A column flag either terminates with a small remaining subspace, or extends by a
column where the row functional vanishes on the remaining subspace. -/
inductive ColumnFlag (row : U →ₗ[F] F) (W : Submodule F (X →ₗ[F] U)) : Submodule F X → Prop
  | finish (Q : Submodule F X) (v : X) (hv : v ∉ Q)
      (hsmall : finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U)) < finrank F U)
      (hz : ∀ w ∈ W ⊓ mapsVanishingOn Q, w v = 0) : ColumnFlag row W Q
  | step (Q : Submodule F X) (v : X) (hv : v ∉ Q)
      (hz : ∀ w ∈ W ⊓ mapsVanishingOn Q, row (w v) = 0)
      (next : ColumnFlag row W (Q ⊔ F ∙ v)) : ColumnFlag row W Q

namespace ColumnFlag

variable [Module.Finite F X] [Module.Finite F Y] [Module.Finite F U]
  {ι : Type*} [Fintype ι] {a : ι → (Y →ₗ[F] U) →ₗ[F] F}
  {b : ι → (X →ₗ[F] Y) →ₗ[F] F} {c : ι → X →ₗ[F] U}
  {row : U →ₗ[F] F} {W : Submodule F (X →ₗ[F] U)}

local notation "μ" => LinearMap.llcomp F X Y U
local notation "Left" => LinearMap.ker (LinearMap.llcomp F Y U F row)

private theorem exists_apply_ne_zero {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (f : V →ₗ[F] V') (hf : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! h
  exact hf (LinearMap.ext h)

omit [Module.Finite F X] in
private theorem extend_column {Q : Submodule F X} {v : X}
    (hrow : row ≠ 0) (hd : ∀ x y, μ x y = ∑ i, (a i x * b i y) • c i)
    (hz : ∀ w ∈ W ⊓ mapsVanishingOn Q, row (w v) = 0)
    (hsep : Separates a b c Left (mapsVanishingOn (Q ⊔ F ∙ v)) W) :
    Separates a b c Left (mapsVanishingOn Q) W := by
  refine hsep.extend_second hd fun g hg hgn => ?_
  have hgv : g v ≠ 0 := fun h => hgn (mapsVanishingOn_sup_singleton.mpr ⟨hg, h⟩)
  obtain ⟨u, hu⟩ := exists_apply_ne_zero row hrow
  obtain ⟨f, -, hf⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F Y)
    (fun h => hgv ((Submodule.mem_bot F).mp h)) u
  refine ⟨f, fun h => ?_⟩
  obtain ⟨_, ⟨g', rfl⟩, w, hw, he⟩ := Submodule.mem_sup.mp h
  have hwr : w ∈ mapsVanishingOn Q := by
    apply mem_mapsVanishingOn.mpr
    intro x hx
    have he' := congrArg (fun w : X →ₗ[F] U => w x) he
    change (g' : Y →ₗ[F] U) (g x) + w x = f (g x) at he'
    simpa only [(mem_mapsVanishingOn.mp hg) x hx, map_zero, zero_add] using he'
  have h0 : row ((g' : Y →ₗ[F] U) (g v)) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp g'.2) (g v)
  have he' := congrArg (fun w : X →ₗ[F] U => row (w v)) he
  change row ((g' : Y →ₗ[F] U) (g v) + w v) = row (f (g v)) at he'
  rw [map_add, h0, hz w ⟨hw, hwr⟩, zero_add, hf] at he'
  exact hu he'.symm

private theorem separates_finish {Q : Submodule F X} {v : X}
    (hd : ∀ x y, μ x y = ∑ i, (a i x * b i y) • c i) (hv : v ∉ Q)
    (hsmall : finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U)) < finrank F U)
    (hz : ∀ w ∈ W ⊓ mapsVanishingOn Q, w v = 0) :
    Separates a b c Left (mapsVanishingOn (Q ⊔ F ∙ v)) W := by
  let V : Submodule F (X →ₗ[F] Y) := mapsVanishingOn (Q ⊔ F ∙ v)
  have hsep : Separates a b c ⊥ V W := by
    refine Separates.bot_bot.extend_second hd fun g hg hg0 => ?_
    have hr : LinearMap.range (((μ).flip g).comp (⊥ : Submodule F (Y →ₗ[F] U)).subtype) = ⊥ := by
      apply LinearMap.range_eq_bot.mpr
      apply LinearMap.ext
      intro x
      rw [show x = 0 from Subsingleton.elim _ _, map_zero, LinearMap.zero_apply]
    rw [hr, bot_sup_eq]
    by_contra! h
    obtain ⟨x, hx⟩ := exists_apply_ne_zero g (fun h => hg0 (h.symm ▸ Submodule.zero_mem _))
    let R := W ⊓ mapsVanishingOn Q
    let l : R →ₗ[F] U := (LinearMap.applyₗ (R := F) x).comp R.subtype
    have hs : Function.Surjective l := by
      intro u
      obtain ⟨f, -, hf⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F Y)
        (fun h => hx ((Submodule.mem_bot F).mp h)) u
      have hfg : f.comp g ∈ mapsVanishingOn Q := mem_mapsVanishingOn.mpr fun y hy => by
        change f (g y) = 0
        rw [(mem_mapsVanishingOn.mp (mapsVanishingOn_sup_singleton.mp hg).1) y hy, map_zero]
      exact ⟨⟨f.comp g, h f, hfg⟩, hf⟩
    exact hsmall.not_ge (LinearMap.finrank_le_finrank_of_surjective hs)
  refine hsep.extend_first hd fun f _ hf0 => ?_
  obtain ⟨y, hy⟩ := exists_apply_ne_zero f (fun h => hf0 (h.symm ▸ Submodule.zero_mem _))
  obtain ⟨g, hg, hgv⟩ := exists_mapVanishingOn_eval Q hv y
  refine ⟨g, fun h => ?_⟩
  obtain ⟨_, ⟨g', rfl⟩, w, hw, he⟩ := Submodule.mem_sup.mp h
  have hwQ : w ∈ mapsVanishingOn Q := by
    apply mem_mapsVanishingOn.mpr
    intro x hx
    have he' := congrArg (fun w : X →ₗ[F] U => w x) he
    change f ((g' : X →ₗ[F] Y) x) + w x = f (g x) at he'
    have h0 := (mem_mapsVanishingOn.mp (mapsVanishingOn_sup_singleton.mp g'.2).1) x hx
    simpa only [h0, (mem_mapsVanishingOn.mp hg) x hx, map_zero, zero_add] using he'
  have he' := congrArg (fun w : X →ₗ[F] U => w v) he
  change f ((g' : X →ₗ[F] Y) v) + w v = f (g v) at he'
  rw [(mapsVanishingOn_sup_singleton.mp g'.2).2, map_zero, hz w ⟨hw, hwQ⟩,
    add_zero, hgv] at he'
  exact hy he'.symm

private theorem separates_at [Nontrivial U] {Q : Submodule F X} (h : ColumnFlag row W Q)
    (hrow : row ≠ 0) (hd : ∀ x y, μ x y = ∑ i, (a i x * b i y) • c i) :
    Separates a b c Left (mapsVanishingOn Q) W := by
  induction h with
  | finish Q v hv hsmall hz =>
    exact extend_column hrow hd (fun w hw => (congrArg row (hz w hw)).trans (map_zero _))
      (separates_finish hd hv hsmall hz)
  | step Q v hv hz next ih => exact extend_column hrow hd hz ih

/-- A flag starting at zero yields separation on the full first input and on maps
vanishing at its first column in the second input. -/
theorem separates_of_bot [Nontrivial U] (h : ColumnFlag row W ⊥)
    (hrow : row ≠ 0) (hd : ∀ x y, μ x y = ∑ i, (a i x * b i y) • c i) :
    ∃ v : X, v ≠ 0 ∧ Separates a b c ⊤ (mapsVanishingOn (F ∙ v)) W := by
  have extend {v : X} (hv : v ∉ (⊥ : Submodule F X))
      (hz : ∀ w ∈ W, row (w v) = 0)
      (hs : Separates a b c Left (mapsVanishingOn ((⊥ : Submodule F X) ⊔ F ∙ v)) W) :
      ∃ v : X, v ≠ 0 ∧ Separates a b c ⊤ (mapsVanishingOn (F ∙ v)) W := by
    let B : Submodule F (X →ₗ[F] Y) := mapsVanishingOn (F ∙ v)
    have hs' : Separates a b c Left B W := by simpa only [bot_sup_eq] using hs
    refine ⟨v, fun h => hv ((Submodule.mem_bot F).mpr h), hs'.extend_first hd fun f _ hf => ?_⟩
    have hfn : row.comp f ≠ 0 := fun he => hf (LinearMap.mem_ker.mpr he)
    obtain ⟨y, hy⟩ := exists_apply_ne_zero (row.comp f) hfn
    obtain ⟨g, -, hg⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F X) hv y
    refine ⟨g, fun h => ?_⟩
    obtain ⟨_, ⟨g', rfl⟩, w, hw, he⟩ := Submodule.mem_sup.mp h
    have he' := congrArg (fun w : X →ₗ[F] U => row (w v)) he
    change row (f ((g' : X →ₗ[F] Y) v) + w v) = row (f (g v)) at he'
    have h0 := mem_mapsVanishingOn.mp g'.2 v (Submodule.mem_span_singleton_self v)
    rw [map_add, h0, map_zero, map_zero, hz w hw, add_zero, hg] at he'
    exact hy he'.symm
  have hzero (w : X →ₗ[F] U) : w ∈ mapsVanishingOn (⊥ : Submodule F X) := by
    exact mem_mapsVanishingOn.mpr fun x hx => ((Submodule.mem_bot F).mp hx).symm ▸ map_zero w
  cases h with
  | finish _ v hv hsmall hz =>
    exact extend hv (fun w hw => (congrArg row (hz w ⟨hw, hzero w⟩)).trans (map_zero _))
      (separates_finish hd hv hsmall hz)
  | step _ v hv hz next =>
    exact extend hv (fun w hw => hz w ⟨hw, hzero w⟩) (separates_at next hrow hd)

end ColumnFlag

end OpenTanuki
