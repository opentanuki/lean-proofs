import OpenTanuki.Standard.BlaeserNormalized

/-! A common zero of selected outputs yields a singular input for the rectangular
matrix multiplication lower bound, with a possible exchange of the dual inputs. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {X Y U : Type*}
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [AddCommGroup U] [Module F U]
  [Module.Finite F X] [Module.Finite F Y] [Module.Finite F U]
  {ι : Type*} [Fintype ι]
  {a : ι → (Y →ₗ[F] U) →ₗ[F] F} {b : ι → (X →ₗ[F] Y) →ₗ[F] F} {c : ι → X →ₗ[F] U}

omit [Fintype ι] in
/-- An independent spanning set of forms gives an equivalence to its evaluation coordinates. -/
theorem exists_evalEquiv_of_basis {M : Type*} [AddCommGroup M] [Module F M]
    [Module.Finite F M] (f : ι → M →ₗ[F] F) (G : Finset ι)
    (hli : LinearIndepOn F f (G : Set ι)) (hsp : termSpan (F := F) f G = ⊤) :
    ∃ e : M ≃ₗ[F] (G → F), ∀ x (i : G), e x i = f i x := by
  classical
  let g : G → Dual F M := fun i => f i
  have hs : Set.range g = f '' (G : Set ι) := by
    ext
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
  have hg : LinearIndependent F g := hli
  let B : Basis G F (Dual F M) := Basis.mk hg (by rw [hs]; exact hsp.ge)
  let e := (Module.evalEquiv F M).trans B.dualBasis.equivFun
  exact ⟨e, fun x i => by simp only [e, LinearEquiv.trans_apply, Basis.dualBasis_equivFun,
    Module.evalEquiv_apply, Module.Dual.eval_apply, B, Basis.coe_mk, g]⟩

private theorem eval_basis_apply {M : Type*} [AddCommGroup M] [Module F M] {G : Finset ι}
    (f : ι → M →ₗ[F] F) (e : M ≃ₗ[F] (G → F)) (he : ∀ x (i : G), e x i = f i x)
    (i j : G) (hn : i ≠ j) : f i (Basis.ofEquivFun e j) = 0 := by
  rw [← he _ i, ← Basis.ofEquivFun_repr_apply, Basis.repr_self, Finsupp.single_eq_of_ne hn]

omit [Module.Finite F X] in
private theorem exists_singular_right {n m : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (hY : finrank F Y = m) (hU : finrank F U = n)
    (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i)
    (S W : Finset ι) (hSW : Disjoint S W) (hW : W.card = 2 * n - 2)
    (e₀ : (Y →ₗ[F] U) ≃ₗ[F] (S → F)) (he₀ : ∀ A (i : S), e₀ A i = a i A)
    (row : U →ₗ[F] F) (v : X) (hrow : row ≠ 0) (hv : v ≠ 0)
    (hz : ∀ i ∈ W, row (c i v) = 0) (hlen : Fintype.card ι = 2 * (n * m) + 2 * n - m - 3) :
    ∃ (T : Finset ι), T.card < n * m ∧ ∀ B, (∀ i ∈ T, b i B = 0) → ¬ Function.Injective B := by
  classical
  let L := mapsInto (X := Y) row.ker
  obtain ⟨s, hsS, hsc, e, he⟩ := exists_eval_basis_in S (fun i => (a i).comp L.subtype) (by
    intro x hx
    apply Subtype.ext
    apply e₀.injective
    funext i
    change e₀ (x : Y →ₗ[F] U) i = e₀ 0 i
    rw [map_zero, Pi.zero_apply, he₀]
    exact hx i i.2)
  have hldim : finrank F L = (n - 1) * m := by
    have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hrow
    rw [finrank_mapsInto, hY, show finrank F row.ker = n - 1 by omega]
  obtain ⟨p, hp⟩ := exists_substitution_of_eval_basis L a e he
  let T := univ \ (s ∪ W)
  have hTc : T.card < n * m := by
    change (univ \ (s ∪ W)).card < _
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint (hSW.mono_left hsS), card_univ,
      hlen, hsc, hldim, hW]
    have hmul : (n - 1) * m + m = n * m := by rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
    omega
  refine ⟨T, hTc, fun B hB hBi => ?_⟩
  have hy : B v ≠ 0 := fun h => hv (hBi (h.trans (map_zero B).symm))
  obtain ⟨u, hu⟩ : ∃ u, row u ≠ 0 := by
    by_contra! h
    exact hrow (LinearMap.ext h)
  obtain ⟨A, -, hA⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F Y)
    (fun h => hy ((Submodule.mem_bot F).mp h)) u
  let l : (X →ₗ[F] U) →ₗ[F] F := row.comp (LinearMap.applyₗ (R := F) v)
  have h := congrArg l (hd (A - p A) B)
  have hleft : l ((A - p A).comp B) = row u := by
    change row (A (B v) - (p A : Y →ₗ[F] U) (B v)) = _
    have hpz := LinearMap.mem_ker.mp (mem_mapsInto.mp (p A).2 (B v))
    rw [map_sub, hA, hpz, sub_zero]
  rw [hleft, map_sum] at h
  apply hu
  rw [h]
  apply sum_eq_zero
  intro i _
  by_cases his : i ∈ s
  · rw [hp A ⟨i, his⟩, zero_mul, zero_smul, map_zero]
  · by_cases hiW : i ∈ W
    · rw [map_smul]
      change (a i (A - p A) * b i B) • row (c i v) = 0
      rw [hz i hiW, smul_zero]
    · have hiT : i ∈ T := mem_sdiff.mpr ⟨mem_univ i, fun h => (mem_union.mp h).elim his hiW⟩
      rw [hB i hiT, mul_zero, zero_smul, map_zero]

/-- A set of `2*n-2` outputs sharing a nontrivial row-column zero and disjoint from
a basis of left forms rules out a decomposition with `2*n*m+2*n-m-3` terms. -/
theorem composition_not_short_of_common_zero {n m : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (hX : finrank F X = n) (hY : finrank F Y = m) (hU : finrank F U = n)
    (hd : ∀ A B, A.comp B = ∑ i, (a i A * b i B) • c i)
    (S W : Finset ι) (hSW : Disjoint S W) (hW : W.card = 2 * n - 2)
    (e₀ : (Y →ₗ[F] U) ≃ₗ[F] (S → F)) (he₀ : ∀ A (i : S), e₀ A i = a i A)
    (row : U →ₗ[F] F) (v : X) (hrow : row ≠ 0) (hv : v ≠ 0)
    (hz : ∀ i ∈ W, row (c i v) = 0) (hlen : Fintype.card ι = 2 * (n * m) + 2 * n - m - 3) :
    False := by
  classical
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (show 0 < finrank F U by omega)
  obtain ⟨T, hTc, hsing⟩ := exists_singular_right hn hm hY hU hd S W hSW hW e₀ he₀ row v hrow hv hz hlen
  have htop : termSpan (F := F) b univ = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro B hB
    obtain ⟨i, hi⟩ : ∃ i, b i B ≠ 0 := by
      by_contra! h
      exact hB (composition_right_forms_detect hd B h)
    exact ⟨b i, ⟨i, mem_univ i, rfl⟩, hi⟩
  obtain ⟨T₀, hT₀T, hT₀li, hT₀sp⟩ := termSpan.exists_basis_subset (F := F) b T
  obtain ⟨G, hT₀G, -, hGli, hGsp⟩ := termSpan.exists_extension (subset_univ T₀) hT₀li
  rw [htop] at hGsp
  obtain ⟨e, he⟩ := exists_evalEquiv_of_basis b G hGli hGsp
  have hGc : G.card = n * m := by
    have h := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_linearMap, hX, hY] at h
    exact h.symm
  have hT₀c := card_le_card hT₀T
  obtain ⟨i, hiG, hiT⟩ := exists_mem_notMem_of_card_lt_card (show T₀.card < G.card by omega)
  let i₀ : G := ⟨i, hiG⟩
  let B := Basis.ofEquivFun e
  let y := B i₀
  have hy : y ≠ 0 := B.ne_zero _
  have hyT : ∀ j ∈ T, b j y = 0 := by
    have hspan : termSpan b T₀ ≤ (Module.Dual.eval F (X →ₗ[F] Y) y).ker := by
      refine termSpan.le fun j hj => ?_
      refine eval_basis_apply b e he ⟨j, hT₀G hj⟩ i₀ (fun h => ?_)
      have heq : j = i := congrArg Subtype.val h
      exact hiT (heq ▸ hj)
    intro j hj
    exact LinearMap.mem_ker.mp (hspan (by rw [hT₀sp]; exact termSpan.mem hj))
  have hySing : ¬ Function.Injective y := hsing y hyT
  obtain ⟨w, hw⟩ : ∃ w : X, y w ≠ 0 := by
    by_contra! h
    exact hy (LinearMap.ext h)
  have hwne : w ≠ 0 := fun h => hw (h.symm ▸ map_zero y)
  let l : (X →ₗ[F] Y) →ₗ[F] Y := LinearMap.applyₗ (R := F) w
  let p (j : G) := l (B j)
  have hpsp : termSpan (F := F) p univ = ⊤ := by
    have hs : p '' ((univ : Finset G) : Set G) = l '' Set.range B := by
      rw [coe_univ, Set.image_univ]
      exact Set.range_comp' l B
    rw [termSpan, hs, Submodule.span_image, B.span_eq, Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro u
    obtain ⟨f, -, hf⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F X)
      (fun h => hwne ((Submodule.mem_bot F).mp h)) u
    exact ⟨f, hf⟩
  have hp₀ : LinearIndepOn F p ({i₀} : Finset G) := by
    rw [coe_singleton, linearIndepOn_singleton_iff]
    exact hw
  obtain ⟨P, hiP, -, hPli, hPsp⟩ := termSpan.exists_extension (subset_univ {i₀}) hp₀
  have hPc := termSpan.finrank_eq_card hPli
  rw [hPsp, hpsp, finrank_top, hY] at hPc
  obtain ⟨P', hP', hP'c⟩ := exists_subset_card_eq (show m - n ≤ (P \ {i₀}).card by
    rw [card_sdiff_of_subset hiP, card_singleton]; omega)
  let Q := insert i₀ P'
  have hiQ : i₀ ∈ Q := mem_insert_self _ _
  have hQc : Q.card = m - n + 1 := by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (hP' h)).2 (mem_singleton_self _)), hP'c]
  have hQli : LinearIndepOn F p (Q : Set G) := hPli.mono (coe_subset.mpr (by
    intro j hj
    obtain rfl | hj := mem_insert.mp hj
    · exact hiP (mem_singleton_self _)
    · exact sdiff_subset (hP' hj)))
  let C := Q.map ⟨Subtype.val, Subtype.val_injective⟩
  have hCG : C ⊆ G := by
    intro j hj
    obtain ⟨j', -, rfl⟩ := mem_map.mp hj
    exact j'.2
  have hC : i ∈ C := mem_map.mpr ⟨i₀, hiQ, rfl⟩
  have hCc : C.card = m - n + 1 := by rw [card_map, hQc]
  let R := G \ C
  let D := univ \ R
  have hRc : R.card = n * m + n - m - 1 := by
    rw [card_sdiff_of_subset hCG, hGc, hCc]
    omega
  have hmM : m ≤ n * m := by simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ n by omega)
  have hcut : 2 * (n * m) + 2 * n - m - 3 < 2 * (n * m) + 2 * n - m - 2 := by omega
  by_cases hk : ∃ x : Y →ₗ[F] U, x ≠ 0 ∧ ∀ j ∈ D, a j x = 0
  · obtain ⟨x, hx, hxD⟩ := hk
    have hQker : termSpan (F := F) p Q ≤ x.ker := by
      refine termSpan.le fun j hj => ?_
      have hjC : j.val ∈ C := mem_map.mpr ⟨j, hj, rfl⟩
      have hf : x.comp (B j) = 0 := by
        rw [hd]
        apply sum_eq_zero
        intro k _
        by_cases hkR : k ∈ R
        · obtain ⟨hkG, hkC⟩ := mem_sdiff.mp hkR
          have hkj : (⟨k, hkG⟩ : G) ≠ j := fun h => by
            have heq : k = j.val := congrArg Subtype.val h
            exact hkC (heq.symm ▸ hjC)
          rw [eval_basis_apply b e he _ _ hkj, mul_zero, zero_smul]
        · have hkD : k ∈ D := mem_sdiff.mpr ⟨mem_univ _, hkR⟩
          rw [hxD k hkD, zero_mul, zero_smul]
      exact LinearMap.congr_fun hf w
    have hxs : ¬ Function.Surjective x := by
      intro hs
      have hdim := x.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hs, finrank_top, hU, hY] at hdim
      have hkdim := Submodule.finrank_mono hQker
      rw [termSpan.finrank_eq_card hQli, hQc] at hkdim
      omega
    obtain ⟨T', hT', hT'c⟩ := exists_subset_card_eq (show n * m + n - m - 1 ≤ (univ \ G).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hGc, hlen]
      omega)
    have hGT' : Disjoint G T' := disjoint_left.mpr fun j hjG hjT => (mem_sdiff.mp (hT' hjT)).2 hjG
    have hxT' : ∀ j ∈ T', a j x = 0 := fun j hj => hxD j (mem_sdiff.mpr
      ⟨mem_univ _, fun h => (mem_sdiff.mp (hT' hj)).2 (mem_sdiff.mp h).1⟩)
    have hbound := composition_card_blaeser_of_singular_left hn hm hX hY hU hd G T'
      hGT' hT'c.ge e he x hx hxs hxT'
    exact (hcut.not_ge (hlen ▸ hbound))
  · obtain ⟨S', hS', -, e', he'⟩ := exists_eval_basis_in D a (fun x hx => by
      by_contra h
      exact hk ⟨x, h, hx⟩)
    have hSR : Disjoint S' R := disjoint_left.mpr fun j hjS hjR => (mem_sdiff.mp (hS' hjS)).2 hjR
    have hyR : ∀ j ∈ R, b j y = 0 := by
      intro j hj
      refine eval_basis_apply b e he ⟨j, (mem_sdiff.mp hj).1⟩ i₀ (fun heq => ?_)
      have hh : j = i := congrArg Subtype.val heq
      exact (mem_sdiff.mp hj).2 (hh.symm ▸ hC)
    let t := dualMapEquiv F X Y
    let t' := dualMapEquiv F Y U
    have ht : t y ≠ 0 := fun h => hy (t.injective (h.trans (map_zero t).symm))
    have hts : ¬ Function.Surjective (t y) := fun h => hySing (LinearMap.dualMap_surjective_iff.mp h)
    have hdimX : finrank F (Dual F U) = n := Subspace.dual_finrank_eq.trans hU
    have hdimY : finrank F (Dual F Y) = m := Subspace.dual_finrank_eq.trans hY
    have hdimU : finrank F (Dual F X) = n := Subspace.dual_finrank_eq.trans hX
    let b' := fun j => (b j).comp t.symm.toLinearMap
    let a' := fun j => (a j).comp t'.symm.toLinearMap
    let c' := fun j => dualMapEquiv F X U (c j)
    have hbound := composition_card_blaeser_of_singular_left (a := b') (b := a') (c := c')
      hn hm hdimX hdimY hdimU
      (composition_dual_formula hd) S' R hSR hRc.ge (t'.symm.trans e')
      (fun B j => he' (t'.symm B) j) (t y) ht hts
      (fun j hj => by
        change b j (t.symm (t y)) = 0
        rw [LinearEquiv.symm_apply_apply]
        exact hyR j hj)
    exact hcut.not_ge (hlen ▸ hbound)

end OpenTanuki
