import OpenTanuki.Standard.ColumnFlag

/-! Construction of column flags from dimension bounds. Adjoining a column removes
the rank of its evaluation map from the remaining output subspace. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {X U : Type*}
  [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]

theorem mapsVanishingOn_antitone : Antitone (mapsVanishingOn (F := F) (X := X) (Y := U)) := by
  intro Q Q' h f hf
  exact mem_mapsVanishingOn.mpr fun x hx => (mem_mapsVanishingOn.mp hf) x (h hx)

theorem mapsVanishingOn_sup_singleton_eq (Q : Submodule F X) (v : X) :
    mapsVanishingOn (Q ⊔ F ∙ v) = mapsVanishingOn Q ⊓
      LinearMap.ker (LinearMap.applyₗ (R := F) (M₂ := U) v) := by
  ext f
  exact mapsVanishingOn_sup_singleton

variable [Module.Finite F X] [Module.Finite F U]

theorem finrank_sup_singleton_of_notMem (Q : Submodule F X) {v : X} (hv : v ∉ Q) :
    finrank F (Q ⊔ F ∙ v : Submodule F X) = finrank F Q + 1 := by
  have he := Q.finrank_sup_add_finrank_inf_eq (F ∙ v)
  have hd := Submodule.disjoint_span_singleton_of_notMem hv
  have hv' : v ≠ 0 := fun h => hv (h.symm ▸ Q.zero_mem)
  rwa [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv'] at he

theorem finrank_map_add_finrank_inf_ker {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (R : Submodule F M) [Module.Finite F R] (l : M →ₗ[F] N) :
    finrank F (R.map l) + finrank F (R ⊓ LinearMap.ker l : Submodule F M) = finrank F R := by
  let l' := l.domRestrict R
  have he : (LinearMap.ker l').map R.subtype = R ⊓ LinearMap.ker l := by
    change (LinearMap.ker (l.comp R.subtype)).map R.subtype = _
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
  have hd : finrank F (LinearMap.ker l') = finrank F (R ⊓ LinearMap.ker l : Submodule F M) := by
    have h := (Submodule.equivSubtypeMap R (LinearMap.ker l')).finrank_eq
    rw [he] at h
    exact h
  have h := l'.finrank_range_add_finrank_ker
  change finrank F (LinearMap.range (l.domRestrict R)) + finrank F (LinearMap.ker l') = _ at h
  rwa [LinearMap.range_domRestrict, hd] at h

theorem evaluation_finrank_add (W : Submodule F (X →ₗ[F] U)) (Q : Submodule F X) (v : X) :
    finrank F ((W ⊓ mapsVanishingOn Q).map (LinearMap.applyₗ (R := F) v)) +
      finrank F (W ⊓ mapsVanishingOn (Q ⊔ F ∙ v) : Submodule F (X →ₗ[F] U)) =
      finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U)) := by
  rw [mapsVanishingOn_sup_singleton_eq, ← inf_assoc]
  exact finrank_map_add_finrank_inf_ker _ _

private theorem exists_mem_of_finrank_lt {M : Type*} [AddCommGroup M] [Module F M]
    [Module.Finite F M] {P Q : Submodule F M} (h : finrank F P < finrank F Q) :
    ∃ v ∈ Q, v ∉ P := by
  by_contra! hh
  exact h.not_ge (Submodule.finrank_mono hh)

omit [Module.Finite F U] in
theorem exists_nonzero_row (E : Submodule F U) (h : finrank F E < finrank F U) :
    ∃ row : U →ₗ[F] F, row ≠ 0 ∧ E ≤ LinearMap.ker row := by
  have he : E < ⊤ := lt_top_iff_ne_top.mpr (by intro hh; rw [hh, finrank_top] at h; omega)
  obtain ⟨f, hne, hmap⟩ := E.exists_dual_map_eq_bot_of_lt_top he inferInstance
  refine ⟨f, hne, fun x hx => ?_⟩
  have hf : f x ∈ E.map f := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  rwa [hmap, Submodule.mem_bot] at hf

private theorem evaluation_rank_pos {R : Submodule F (X →ₗ[F] U)} {v : X}
    (h : ∃ w ∈ R, w v ≠ 0) : 0 < finrank F (R.map (LinearMap.applyₗ (R := F) v)) := by
  obtain ⟨w, hw, hv⟩ := h
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨w v, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩, fun he => hv (congrArg Subtype.val he)⟩

namespace ColumnFlag

/-- A small remaining subspace admits a flag for a specified row functional. -/
theorem of_small_remaining (row : U →ₗ[F] F) (W : Submodule F (X →ₗ[F] U)) (Q : Submodule F X)
    (hcols : finrank F Q + finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U)) < finrank F X)
    (hrows : finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U)) < finrank F U) :
    ColumnFlag row W Q := by
  let R := W ⊓ mapsVanishingOn Q
  let l : X →ₗ[F] Module.Dual F R :=
    { toFun := fun x =>
        { toFun := fun w => row ((w : X →ₗ[F] U) x)
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      map_add' := fun x y => LinearMap.ext fun w => by
        change row ((w : X →ₗ[F] U) (x + y)) = row ((w : X →ₗ[F] U) x) + row ((w : X →ₗ[F] U) y)
        simp only [map_add]
      map_smul' := fun c x => LinearMap.ext fun w => by
        change row ((w : X →ₗ[F] U) (c • x)) = c • row ((w : X →ₗ[F] U) x)
        simp only [LinearMap.map_smul] }
  have hs := l.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range l)
  rw [Subspace.dual_finrank_eq] at hr
  change finrank F Q + finrank F R < finrank F X at hcols
  change finrank F R < finrank F U at hrows
  obtain ⟨v, hvl, hv⟩ := exists_mem_of_finrank_lt (show finrank F Q < finrank F (LinearMap.ker l) by
    omega)
  by_cases hz : ∀ w ∈ R, w v = 0
  · exact .finish Q v hv hrows hz
  · have hpositive : 0 < finrank F (R.map (LinearMap.applyₗ (R := F) v)) :=
      evaluation_rank_pos (by push Not at hz; exact hz)
    have hdim := evaluation_finrank_add W Q v
    change finrank F (R.map (LinearMap.applyₗ (R := F) v)) + _ = finrank F R at hdim
    have hdec : finrank F (W ⊓ mapsVanishingOn (Q ⊔ F ∙ v) : Submodule F (X →ₗ[F] U)) <
        finrank F R := by omega
    have hq := finrank_sup_singleton_of_notMem Q hv
    refine .step Q v hv (fun w hw => ?_)
      (of_small_remaining row W (Q ⊔ F ∙ v) (by rw [hq]; omega) (hdec.trans hrows))
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hvl) (⟨w, hw⟩ : R)
termination_by finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U))
decreasing_by exact hdec

/-- A flag inside `H` can be chosen with a nonzero row vanishing on `E` when the
remaining dimensions outside the terminal subspace fit both the row and column budgets. -/
theorem exists_of_terminal_subspace (W : Submodule F (X →ₗ[F] U)) (H Q : Submodule F X)
    (E : Submodule F U) (hQ : Q ≤ H)
    (hsmall : finrank F (W ⊓ mapsVanishingOn H : Submodule F (X →ₗ[F] U)) < finrank F U)
    (hcols : finrank F Q + (finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U)) -
        finrank F (W ⊓ mapsVanishingOn H : Submodule F (X →ₗ[F] U))) < finrank F H)
    (hrows : finrank F E + (finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U)) -
        finrank F (W ⊓ mapsVanishingOn H : Submodule F (X →ₗ[F] U))) < finrank F U) :
    ∃ row : U →ₗ[F] F, row ≠ 0 ∧ E ≤ LinearMap.ker row ∧ ColumnFlag row W Q := by
  let S := W ⊓ mapsVanishingOn H
  let R := W ⊓ mapsVanishingOn Q
  have hSR : S ≤ R := inf_le_inf_left _ (mapsVanishingOn_antitone hQ)
  by_cases he : R = S
  · obtain ⟨v, hvH, hvQ⟩ := exists_mem_of_finrank_lt (show finrank F Q < finrank F H by omega)
    obtain ⟨row, hrow, hr⟩ := exists_nonzero_row E (by omega)
    refine ⟨row, hrow, hr, .finish Q v hvQ ?_ fun w hw => ?_⟩
    · change finrank F R < finrank F U
      rw [he]
      exact hsmall
    · have hw' : w ∈ S := he ▸ hw
      exact (mem_mapsVanishingOn.mp hw'.2) v hvH
  · obtain ⟨w, hwR, hwS⟩ := (IsConcreteLE.not_le_iff_exists.mp (fun hle => he (le_antisymm hle hSR)))
    have hwH : w ∉ mapsVanishingOn H := fun h => hwS ⟨hwR.1, h⟩
    rw [mem_mapsVanishingOn] at hwH
    push Not at hwH
    obtain ⟨v, hvH, hwv⟩ := hwH
    have hvQ : v ∉ Q := fun h => hwv ((mem_mapsVanishingOn.mp hwR.2) v h)
    let T := R.map (LinearMap.applyₗ (R := F) v)
    have hp : 0 < finrank F T := evaluation_rank_pos ⟨w, hwR, hwv⟩
    let Q' := Q ⊔ F ∙ v
    let R' := W ⊓ mapsVanishingOn Q'
    have hQ' : Q' ≤ H := sup_le hQ ((Submodule.span_singleton_le_iff_mem v H).mpr hvH)
    have hSR' : finrank F S ≤ finrank F R' :=
      Submodule.finrank_mono (inf_le_inf_left _ (mapsVanishingOn_antitone hQ'))
    have hdim : finrank F T + finrank F R' = finrank F R := evaluation_finrank_add W Q v
    have hdec : finrank F R' < finrank F R := by omega
    have hq : finrank F Q' = finrank F Q + 1 := finrank_sup_singleton_of_notMem Q hvQ
    have hE := Submodule.finrank_add_le_finrank_add_finrank E T
    change finrank F Q + (finrank F R - finrank F S) < finrank F H at hcols
    change finrank F E + (finrank F R - finrank F S) < finrank F U at hrows
    obtain ⟨row, hrow, hr, hflag⟩ := exists_of_terminal_subspace W H Q' (E ⊔ T) hQ' hsmall
      (show finrank F Q' + (finrank F R' - finrank F S) < finrank F H by omega)
      (show finrank F (E ⊔ T : Submodule F U) + (finrank F R' - finrank F S) < finrank F U by omega)
    refine ⟨row, hrow, le_sup_left.trans hr, .step Q v hvQ (fun w hw => ?_) hflag⟩
    exact LinearMap.mem_ker.mp (hr ((le_sup_right : T ≤ E ⊔ T) (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)))
termination_by finrank F (W ⊓ mapsVanishingOn Q : Submodule F (X →ₗ[F] U))
decreasing_by exact hdec

end ColumnFlag

end OpenTanuki
