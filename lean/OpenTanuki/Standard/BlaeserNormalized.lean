import OpenTanuki.Standard.BlaeserOutput

/-! The rectangular rank bound when some left input has deficient rank and vanishes
on sufficiently many forms outside a basis of the second input. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {X Y U : Type*}
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [AddCommGroup U] [Module F U]
  [Module.Finite F X] [Module.Finite F Y] [Module.Finite F U]
  {ι : Type*} [Fintype ι]
  {a : ι → (Y →ₗ[F] U) →ₗ[F] F} {b : ι → (X →ₗ[F] Y) →ₗ[F] F} {c : ι → X →ₗ[F] U}

/-- Transposition of linear maps between finite-dimensional spaces is a linear equivalence. -/
noncomputable def dualMapEquiv (F X U : Type*) [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup U] [Module F U] [Module.Finite F X] [Module.Finite F U] :
    (X →ₗ[F] U) ≃ₗ[F] (Dual F U →ₗ[F] Dual F X) where
  __ := Module.Dual.transpose
  invFun g := (Module.evalEquiv F U).symm.toLinearMap.comp
    (g.dualMap.comp (Module.evalEquiv F X).toLinearMap)
  left_inv f := by
    apply LinearMap.ext
    intro x
    change (Module.evalEquiv F U).symm (f.dualMap.dualMap ((Module.evalEquiv F X) x)) = f x
    apply (Module.evalEquiv F U).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  right_inv g := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ ((Module.evalEquiv F U).symm (g.dualMap ((Module.evalEquiv F X) x))) = g φ x
    exact LinearMap.congr_fun ((Module.evalEquiv F U).apply_symm_apply
      (g.dualMap ((Module.evalEquiv F X) x))) φ

@[simp] theorem dualMapEquiv_apply (f : X →ₗ[F] U) : dualMapEquiv F X U f = f.dualMap := rfl

theorem mapsInto_map_dualMapEquiv (P : Submodule F U) :
    (mapsInto (X := X) P).map (dualMapEquiv F X U).toLinearMap = mapsVanishingOn P.dualAnnihilator := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine mem_mapsVanishingOn.mpr fun φ hφ => LinearMap.ext fun x => ?_
    exact (P.mem_dualAnnihilator φ).mp hφ _ (mem_mapsInto.mp hf x)
  · intro g hg
    let e := dualMapEquiv F X U
    refine Submodule.mem_map.mpr ⟨e.symm g, mem_mapsInto.mpr fun x => ?_, e.apply_symm_apply g⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P _).mp
    intro φ hφ
    have hz := LinearMap.congr_fun (mem_mapsVanishingOn.mp hg φ hφ) x
    change g φ x = 0 at hz
    rw [← e.apply_symm_apply g] at hz
    exact hz

theorem composition_dual_formula (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i) :
    ∀ (B : Dual F Y →ₗ[F] Dual F X) (A : Dual F U →ₗ[F] Dual F Y),
      B.comp A = ∑ i, ((b i) ((dualMapEquiv F X Y).symm B) *
        (a i) ((dualMapEquiv F Y U).symm A)) • (dualMapEquiv F X U) (c i) := by
  intro B A
  obtain ⟨B, rfl⟩ := (dualMapEquiv F X Y).surjective B
  obtain ⟨A, rfl⟩ := (dualMapEquiv F Y U).surjective A
  simp only [LinearEquiv.symm_apply_apply]
  simpa only [map_sum, map_smul, dualMapEquiv_apply, mul_comm, LinearMap.dualMap_comp_dualMap]
    using congrArg (dualMapEquiv F X U) (hd A B)

omit [Module.Finite F Y] [Module.Finite F U] in
theorem termSpan_composition_output_eq_top [Nontrivial Y]
    (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i) :
    termSpan (F := F) c univ = ⊤ := by
  classical
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  let e := Module.finBasis F X
  refine top_unique fun w _ => ?_
  have hw : w = ∑ j, (e.coord j).smulRight (w (e j)) := by
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smulRight_apply, Basis.coord_apply]
  rw [hw]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨A, -, hA⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F Y)
    (fun h => hy ((Submodule.mem_bot F).mp h)) (w (e j))
  have hf : (e.coord j).smulRight (w (e j)) = A.comp ((e.coord j).smulRight y) := by
    apply LinearMap.ext
    intro x
    simp [hA]
  rw [hf, hd]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (termSpan.mem (mem_univ i))

omit [Module.Finite F X] [Module.Finite F Y] [Module.Finite F U] in
theorem composition_left_forms_detect [Nontrivial X]
    (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i) :
    ∀ A, (∀ i, a i A = 0) → A = 0 := by
  intro A hA
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  apply LinearMap.ext
  intro y
  obtain ⟨B, -, hB⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F X)
    (fun h => hx ((Submodule.mem_bot F).mp h)) y
  have h := LinearMap.congr_fun (hd A B) x
  simpa only [LinearMap.comp_apply, hB, hA, zero_mul, zero_smul, sum_const_zero,
    LinearMap.zero_apply] using h

omit [Module.Finite F X] [Module.Finite F Y] [Module.Finite F U] in
theorem composition_right_forms_detect [Nontrivial U]
    (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i) :
    ∀ B, (∀ i, b i B = 0) → B = 0 := by
  intro B hB
  apply LinearMap.ext
  intro x
  by_contra hx
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨A, -, hA⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F Y)
    (fun h => hx ((Submodule.mem_bot F).mp h)) u
  have h := LinearMap.congr_fun (hd A B) x
  exact hu (by simpa only [LinearMap.comp_apply, hA, hB, mul_zero, zero_smul, sum_const_zero,
    LinearMap.zero_apply] using h)

private theorem card_le_of_columnFlag {n m : ℕ} [Nontrivial U]
    (hX : finrank F X = n) (hY : finrank F Y = m) (hU : finrank F U = n)
    (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i)
    (s : Finset ι) (row : U →ₗ[F] F) (hrow : row ≠ 0)
    (hflag : ColumnFlag row (termSpan c s) ⊥) :
    n * m + (n - 1) * m + s.card ≤ Fintype.card ι := by
  obtain ⟨v, hv, hsep⟩ := hflag.separates_of_bot hrow hd
  have h := hsep.card_le s fun _ hi => termSpan.mem hi
  have hq := (F ∙ v).finrank_quotient_add_finrank
  rw [finrank_span_singleton hv, hX] at hq
  rw [finrank_top, Module.finrank_linearMap, finrank_mapsVanishingOn, hY, hU,
    show finrank F (X ⧸ (F ∙ v)) = n - 1 by omega, mul_comm m n] at h
  exact h

omit [Module.Finite F X] [Module.Finite F Y] [Module.Finite F U] in
private theorem range_leftComp_eq_mapsInto (x : Y →ₗ[F] U) :
    (LinearMap.llcomp F X Y U x : (X →ₗ[F] Y) →ₗ[F] (X →ₗ[F] U)).range = mapsInto x.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact mem_mapsInto.mpr fun v => ⟨f v, rfl⟩
  · intro f hf
    obtain ⟨s, hs⟩ := x.rangeRestrict.exists_rightInverse_of_surjective x.range_rangeRestrict
    have hf' := mem_mapsInto.mp hf
    refine ⟨s.comp (f.codRestrict x.range hf'), LinearMap.ext fun v => ?_⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨f v, hf' v⟩)

/-- A nonzero, nonsurjective left input vanishing on the indicated terms, disjoint
from a basis of the right forms, gives Bläser's rectangular lower bound. -/
theorem composition_card_blaeser_of_singular_left {n m : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (hX : finrank F X = n) (hY : finrank F Y = m) (hU : finrank F U = n)
    (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i)
    (G T : Finset ι) (hGT : Disjoint G T) (hT : n * m + n - m - 1 ≤ T.card)
    (e : (X →ₗ[F] Y) ≃ₗ[F] (G → F)) (he : ∀ B (i : G), e B i = b i B)
    (x : Y →ₗ[F] U) (hx : x ≠ 0) (hxs : ¬ Function.Surjective x) (hxT : ∀ i ∈ T, a i x = 0) :
    2 * (n * m) + 2 * n - m - 2 ≤ Fintype.card ι := by
  classical
  by_contra! hcard
  let P := x.range
  let S := mapsInto (X := X) P
  let R := univ \ (G ∪ T)
  have hGcard : G.card = n * m := by
    have h := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_linearMap, hX, hY] at h
    exact h.symm
  have hRcard : R.card ≤ n - 2 := by
    change (univ \ (G ∪ T)).card ≤ _
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hGT, hGcard, card_univ]
    omega
  let B := Basis.ofEquivFun e
  let g (i : ι) := if hi : i ∈ G then x.comp (B ⟨i, hi⟩) else 0
  let l : (X →ₗ[F] Y) →ₗ[F] (X →ₗ[F] U) := LinearMap.llcomp F X Y U x
  have hg : termSpan g G = S := by
    have hset : g '' (G : Set ι) = l '' Set.range B := by
      ext w
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi' : i ∈ G := hi
        exact ⟨B ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, by simp [g, hi', l, LinearMap.llcomp_apply']⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, i.2, by simp [g, i.2, l, LinearMap.llcomp_apply']⟩
    change Submodule.span F (g '' (G : Set ι)) = S
    rw [hset, Submodule.span_image, B.span_eq,
      Submodule.map_top, range_leftComp_eq_mapsInto]
  obtain ⟨J, hJG, hJli, hJspan⟩ := termSpan.exists_basis_subset (F := F) g G
  have hJdim := termSpan.finrank_eq_card hJli
  rw [hJspan, hg] at hJdim
  let I := J ∪ R
  have hS : S ≤ termSpan c I := by
    rw [← hg, ← hJspan]
    apply termSpan.le
    intro i hi
    rw [show g i = x.comp (B ⟨i, hJG hi⟩) by simp [g, hJG hi], hd]
    refine sum_smul_mem_span_of_zero I c _ fun j hj => ?_
    by_cases hjT : j ∈ T
    · rw [hxT j hjT, zero_mul]
    · have hjG : j ∈ G := by
        by_contra hnot
        exact hj (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ j, fun h =>
          (mem_union.mp h).elim hnot hjT⟩))
      have hji : (⟨j, hjG⟩ : G) ≠ ⟨i, hJG hi⟩ := by
        intro hh
        have heq : j = i := congrArg Subtype.val hh
        exact hj (mem_union_left _ (heq.symm ▸ hi))
      have hb : b j (B ⟨i, hJG hi⟩) = 0 := by
        rw [← he _ ⟨j, hjG⟩, ← Basis.equivFun_ofEquivFun e, Basis.equivFun_apply, Basis.repr_self,
          Finsupp.single_eq_of_ne hji]
      rw [hb, mul_zero]
  have hdef : finrank F (termSpan (F := F) c I) ≤ finrank F S + n - 2 := by
    have h := (termSpan.finrank_le_card (F := F) c I).trans (card_union_le J R)
    omega
  have hP₀ : 0 < finrank F P := by
    have hPne : P ≠ ⊥ := fun h => hx (LinearMap.range_eq_bot.mp h)
    exact Submodule.one_le_finrank_iff.mpr hPne
  have hPn : finrank F P < n := by
    refine lt_of_le_of_ne (by rw [← hU]; exact Submodule.finrank_le _) fun h => ?_
    exact hxs (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans hU.symm)))
  have : Nontrivial Y := Module.nontrivial_of_finrank_pos (show 0 < finrank F Y by omega)
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (show 0 < finrank F U by omega)
  have htop := termSpan_composition_output_eq_top hd
  have hr : n * m + (n - 1) * m + (2 * n - 2) ≤ Fintype.card ι := by
    by_cases hP : 2 ≤ finrank F P
    · obtain ⟨s, hs, row, hrow, hflag⟩ := exists_columnFlag_of_mapsInto hn hX hU P hP hPn I hS hdef htop
      exact (Nat.add_le_add_left hs _).trans (card_le_of_columnFlag hX hY hU hd s row hrow hflag)
    · let e' := dualMapEquiv F X U
      let c' : ι → Dual F U →ₗ[F] Dual F X := e'.toLinearMap ∘ c
      let b' := fun i => (b i).comp (dualMapEquiv F X Y).symm.toLinearMap
      let a' := fun i => (a i).comp (dualMapEquiv F Y U).symm.toLinearMap
      have hmap (s : Finset ι) : (termSpan c s).map e'.toLinearMap = termSpan c' s :=
        termSpan.map (F := F) (N := Dual F U →ₗ[F] Dual F X) c s e'.toLinearMap
      have hP₁ : finrank F P = 1 := by omega
      have hH := Subspace.finrank_add_finrank_dualAnnihilator_eq P
      have hH' : finrank F P.dualAnnihilator + 1 = n := by omega
      have hX' : finrank F (Dual F U) = n := Subspace.dual_finrank_eq.trans hU
      have hY' : finrank F (Dual F Y) = m := Subspace.dual_finrank_eq.trans hY
      have hU' : finrank F (Dual F X) = n := Subspace.dual_finrank_eq.trans hX
      have hS' : mapsVanishingOn (Y := Dual F X) P.dualAnnihilator ≤ termSpan c' I := by
        rw [← mapsInto_map_dualMapEquiv, ← hmap]
        exact Submodule.map_mono hS
      have htop' : termSpan (F := F) c' univ = ⊤ := by
        rw [← hmap, htop, Submodule.map_top, e'.range]
      have hdef' : finrank F (termSpan (F := F) c' I) ≤ n + n - 2 := by
        rw [← hmap,
          ← ((termSpan (F := F) c I).equivMapOfInjective e'.toLinearMap e'.injective).finrank_eq]
        rwa [finrank_mapsInto, hP₁, hX, one_mul] at hdef
      have : Nontrivial (Dual F X) := Module.nontrivial_of_finrank_pos (show 0 < finrank F (Dual F X) by omega)
      obtain ⟨s, hs, row, hrow, hflag⟩ := exists_columnFlag_of_hyperplane hn hX' hU' P.dualAnnihilator
        hH' I hS' hdef' htop'
      exact (Nat.add_le_add_left hs _).trans
        (card_le_of_columnFlag (a := b') (b := a') (c := c') hX' hY' hU'
          (composition_dual_formula hd) s row hrow hflag)
  have hmul : (n - 1) * m + m = n * m := by rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
  omega

end OpenTanuki
