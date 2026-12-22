import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Bilinear.Substitution
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleRing.Matrix

/-! A simple factor of a finite-dimensional algebra contributes at least twice its
dimension minus one to the multiplication rank of the product. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
variable {d : ℕ}

local notation "Mat" => Matrix (Fin (d + 1)) (Fin (d + 1)) D

private def firstRow : Mat →ₗ[F] (Fin (d + 1) → D) where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem firstRow_surjective : Function.Surjective (firstRow : Mat →ₗ[F] _) := by
  intro v
  refine ⟨fun i => if i = 0 then v else 0, ?_⟩
  change (if (0 : Fin (d + 1)) = 0 then v else 0) = v
  exact ite_eq_left rfl

private theorem firstRow_mul_zero (x y : Mat) (hx : firstRow (F := F) x = 0) :
    firstRow (F := F) (x * y) = 0 := by
  funext j
  change ∑ k, x 0 k * y k j = 0
  exact sum_eq_zero fun k _ => by rw [show x 0 k = 0 from congrFun hx k, zero_mul]

private theorem eq_zero_of_eq_zero_mul_left (x : Mat) (I : Ideal Mat) (hI : I ≠ ⊥)
    (h : ∀ b ∈ I, x * b = 0) : x = 0 := by
  obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨i, j, hij⟩ : ∃ i j, b i j ≠ 0 := by
    by_contra! hh
    exact hb0 (by ext i j; exact hh i j)
  ext u k
  have hz := h (Matrix.single k i 1 * b) (I.mul_mem_left _ hb)
  have hz' : (x * Matrix.single k i 1) * b = (0 : Mat) := (mul_assoc _ _ _).trans hz
  have hh := congrArg (fun z : Mat => z u j) hz'
  have he : (((x * Matrix.single k i 1) * b) : Mat) u j = x u k * b i j := by
    rw [Matrix.mul_apply, sum_eq_single i]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro t _ ht
      rw [Matrix.mul_single_apply_of_ne (1 : D) k i u t ht, zero_mul]
    · simp
  exact (mul_eq_zero.mp (he.symm.trans hh)).resolve_right hij

private theorem eq_zero_of_mul_eq_zero_on_firstRow_ker (h : d ≠ 0) (y : Mat)
    (hy : ∀ x : Mat, firstRow (F := F) x = 0 → x * y = 0) : y = 0 := by
  let i : Fin (d + 1) := ⟨1, by omega⟩
  have hi : i ≠ 0 := by intro he; have := congrArg Fin.val he; simp [i] at this
  ext j k
  have hz := hy (Matrix.single i j 1) (by
    funext l
    change Matrix.single i j (1 : D) 0 l = 0
    simp [Matrix.single, hi])
  have he := congrFun (congrFun hz i) k
  simpa only [Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply] using he

private theorem firstRow_condition_eq_zero_of_size_one (W : Submodule F (Fin 1 → D))
    (hW : W ≠ ⊤) (y : Matrix (Fin 1) (Fin 1) D)
    (hy : ∀ x, firstRow (F := F) (d := 0) (x * y) ∈ W) : y = 0 := by
  by_contra hy0
  have hy00 : y 0 0 ≠ 0 := by
    intro h
    apply hy0
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact h
  let z : Matrix (Fin 1) (Fin 1) D := Matrix.single 0 0 (y 0 0)⁻¹
  have hz : z * y = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [z, inv_mul_cancel₀ hy00]
  apply hW (eq_top_iff.mpr ?_)
  intro a _
  obtain ⟨x, rfl⟩ := firstRow_surjective (F := F) (D := D) (d := 0) a
  simpa only [mul_assoc, hz, mul_one] using hy (x * z)

private theorem firstRow_condition_eq_zero_of_dimension_one (hd : d = 0)
    (W : Submodule F (Fin (d + 1) → D)) (hW : W ≠ ⊤) (y : Mat)
    (hy : ∀ x, firstRow (F := F) (x * y) ∈ W) : y = 0 := by
  subst d
  exact firstRow_condition_eq_zero_of_size_one W hW y hy

variable (F D) [Module.Finite F D] (d) (B : Type*) [Ring B] [Algebra F B] [Module.Finite F B]

private theorem matrix_factor_rank_add_le :
    algebraRank F B + (2 * finrank F Mat - 1) ≤ algebraRank F (Mat × B) := by
  classical
  let r := algebraRank F (Mat × B)
  let U := Fin (d + 1) → D
  let ρ : Mat →ₗ[F] U := firstRow
  let V := LinearMap.ker ρ
  obtain ⟨f, g, c, h⟩ := exists_bilinearRank_sum (LinearMap.mul F (Mat × B))
  change Fin r → Mat × B →ₗ[F] F at f g
  change Fin r → Mat × B at c
  change ∀ x y : Mat × B, x * y = ∑ i : Fin r, (f i x * g i y) • c i at h
  have hS (x y : Mat) : x * y = ∑ i : Fin r, (f i (x, 0) * g i (y, 0)) • (c i).1 := by
    simpa only [map_sum, map_smul, LinearMap.fst_apply, Prod.fst_mul] using
      congrArg (LinearMap.fst F Mat B) (h (x, 0) (y, 0))
  let v (i : Fin r) := ρ (c i).1
  have hv : Submodule.span F (v '' (↑(univ : Finset (Fin r)) : Set (Fin r))) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨x, rfl⟩ := firstRow_surjective (F := F) (D := D) (d := d) z
    change ρ x ∈ _
    rw [← mul_one x, hS, map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  obtain ⟨s, _, es, hes⟩ := exists_basis_in univ v hv
  have hsc : s.card = finrank F U := by
    simpa only [Fintype.card_coe] using (Module.finrank_eq_card_basis es).symm
  obtain ⟨w, hws, hwc⟩ := exists_subset_card_eq (s := s) (n := finrank F U - 1) (by rw [hsc]; omega)
  have hwlin : LinearIndependent F (fun i : w => v i) := by
    let ι (i : w) : s := ⟨i, hws i.2⟩
    have hi : Function.Injective ι := fun _ _ hh => Subtype.ext (congrArg (fun i : s => (i : Fin r)) hh)
    have he : ⇑es ∘ ι = fun i : w => v i := funext fun i => hes (ι i)
    rw [← he]
    exact es.linearIndependent.comp ι hi
  let W := Submodule.span F (Set.range fun i : w => v i)
  let bW := Basis.span hwlin
  have hW : W ≠ ⊤ := by
    have hcard : finrank F W = w.card := by
      simpa only [Fintype.card_coe] using Module.finrank_eq_card_basis bW
    have hpos : 0 < finrank F U := Module.finrank_pos
    intro htop
    rw [htop, finrank_top, hwc] at hcard
    omega
  have hrow (x y : Mat) (hx : x ∈ V) : ρ (x * y) = 0 := firstRow_mul_zero x y hx
  have hzero (x y : Mat) (hxy : ρ (x * y) = 0)
      (hkill : ∀ i ∉ w, f i (x, 0) * g i (y, 0) = 0) : x * y = 0 := by
    let k (i : Fin r) := f i (x, 0) * g i (y, 0)
    have he : x * y = ∑ i : w, k i • (c i).1 := by
      rw [hS, sum_coe_sort (s := w) (f := fun i : Fin r => k i • (c i).1)]
      symm
      exact sum_subset (subset_univ w) fun i _ hi => by rw [show k i = 0 from hkill i hi, zero_smul]
    have hz : (∑ i : w, k i • v i) = 0 := by
      simpa only [he, map_sum, map_smul, v] using hxy
    have hk := Fintype.linearIndependent_iff.mp hwlin (fun i : w => k i) hz
    rw [he]
    exact sum_eq_zero fun i _ => by rw [hk i, zero_smul]
  let L₂ : Ideal Mat :=
    { carrier := {y | ∀ x : Mat, ρ (x * y) ∈ W}
      add_mem' := fun ha hb x => by rw [mul_add, map_add]; exact W.add_mem (ha x) (hb x)
      zero_mem' := fun x => by rw [mul_zero, map_zero]; exact W.zero_mem
      smul_mem' := fun s a ha x => by
        change ρ (x * (s * a)) ∈ W
        rw [← mul_assoc]
        exact ha (x * s) }
  have hL₂ : L₂ ≠ ⊤ := by
    intro ht
    have h1 : (1 : Mat) ∈ L₂ := by rw [ht]; trivial
    apply hW (eq_top_iff.mpr ?_)
    intro a _
    obtain ⟨x, rfl⟩ := firstRow_surjective (F := F) (D := D) (d := d) a
    have hx := (show ∀ x : Mat, ρ (x * 1) ∈ W from h1) x
    simpa only [mul_one] using hx
  obtain ⟨L₁, hcompl⟩ := exists_isCompl L₂
  have hL₁ : L₁ ≠ ⊥ := by intro hh; have he := hcompl.sup_eq_top; rw [hh, sup_bot_eq] at he; exact hL₂ he
  let Y := L₂.restrictScalars F
  let f' (i : Fin r) : Mat →ₗ[F] F := (f i).comp (LinearMap.inl F Mat B)
  let g' (i : Fin r) : Mat →ₗ[F] F := (g i).comp (LinearMap.inl F Mat B)
  obtain ⟨t, htw, _, et, het⟩ := exists_eval_basis_in wᶜ (fun i => (g' i).comp Y.subtype) (by
    intro y hy
    apply Subtype.ext
    by_cases hzeroSize : d = 0
    · exact firstRow_condition_eq_zero_of_dimension_one hzeroSize W hW (y : Mat) y.2
    · refine eq_zero_of_mul_eq_zero_on_firstRow_ker (F := F) hzeroSize (y : Mat) fun x hx => ?_
      apply hzero x y (hrow x y hx)
      intro i hi
      exact mul_eq_zero_of_right _ (hy i (mem_compl.mpr hi)))
  obtain ⟨p₂, hp₂⟩ := exists_substitution_of_eval_basis Y g' et het
  obtain ⟨a, hawt, hac, ea, hea⟩ := exists_eval_basis_in (w ∪ t)ᶜ (fun i => (f' i).comp V.subtype) (by
    intro x hx
    apply Subtype.ext
    apply eq_zero_of_eq_zero_mul_left (x : Mat) L₁ hL₁
    intro y hy
    have hz : (x : Mat) * (y - p₂ y) = 0 := by
      apply hzero x _ (hrow x _ x.2)
      intro i hi
      by_cases hit : i ∈ t
      · exact mul_eq_zero_of_right _ (hp₂ y ⟨i, hit⟩)
      · exact mul_eq_zero_of_left (hx i (mem_compl.mpr (notMem_union.mpr ⟨hi, hit⟩))) _
    have hxy : (x : Mat) * y = (x : Mat) * p₂ y := by rwa [mul_sub, sub_eq_zero] at hz
    have hmem₁ : (x : Mat) * y ∈ L₁ := L₁.mul_mem_left _ hy
    have hmem₂ : (x : Mat) * y ∈ L₂ := hxy ▸ L₂.mul_mem_left _ (p₂ y).2
    have hm : (x : Mat) * y ∈ L₂ ⊓ L₁ := ⟨hmem₂, hmem₁⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hm)
  obtain ⟨p₁, hp₁⟩ := exists_substitution_of_eval_basis V f' ea hea
  obtain ⟨b, hbwa, hbc, eb, heb⟩ := exists_eval_basis_in (w ∪ a)ᶜ g' (by
    intro y hy
    have hyl : y ∈ L₂ := by
      intro x
      have he := hS (x - p₁ x) y
      have hs : ρ ((x - p₁ x) * y) = ρ (x * y) := by
        rw [sub_mul, map_sub, hrow (p₁ x) y (p₁ x).2, sub_zero]
      rw [← hs, he, map_sum]
      simp only [map_smul]
      have hm := sum_smul_mem_span_of_zero w v
        (fun i => f i (x - (p₁ x : Mat), 0) * g i (y, 0)) (by
          intro i hi
          by_cases hia : i ∈ a
          · exact mul_eq_zero_of_left (hp₁ x ⟨i, hia⟩) _
          · exact mul_eq_zero_of_right _ (hy i (mem_compl.mpr (notMem_union.mpr ⟨hi, hia⟩))))
      have hwr : v '' (w : Set (Fin r)) = Set.range fun j : w => v j := by ext; aesop
      rwa [hwr] at hm
    have hz : et (⟨y, hyl⟩ : Y) = et 0 := by
      funext i
      rw [map_zero, Pi.zero_apply, het]
      exact hy i (mem_compl.mpr (notMem_union.mpr
        ⟨mem_compl.mp (htw i.2), fun hi => (mem_compl.mp (hawt hi)) (mem_union_right _ i.2)⟩))
    exact congrArg Subtype.val (et.injective hz))
  let β₁ : B →ₗ[F] V := -(ea.symm.toLinearMap.comp (LinearMap.pi fun i : a =>
    (f i).comp (LinearMap.inr F Mat B)))
  let β₂ : B →ₗ[F] Mat := -(eb.symm.toLinearMap.comp (LinearMap.pi fun i : b =>
    (g i).comp (LinearMap.inr F Mat B)))
  let ι₁ : B →ₗ[F] Mat × B := (V.subtype.comp β₁).prod (LinearMap.id : B →ₗ[F] B)
  let ι₂ : B →ₗ[F] Mat × B := β₂.prod (LinearMap.id : B →ₗ[F] B)
  have hk₁ (x : B) (i : a) : f i (ι₁ x) = 0 := by
    let z := ea.symm (fun j : a => f j (0, x))
    change f i (-(z : Mat), x) = 0
    rw [show (-(z : Mat), x) = -((z : Mat), (0 : B)) + (0, x) by simp,
      map_add, map_neg, show f i ((z : Mat), (0 : B)) = ea z i from (hea z i).symm]
    change -(ea (ea.symm (fun j : a => f j (0, x))) i) + f i (0, x) = 0
    rw [ea.apply_symm_apply, neg_add_cancel]
  have hk₂ (x : B) (i : b) : g i (ι₂ x) = 0 := by
    let z := eb.symm (fun j : b => g j (0, x))
    change g i (-z, x) = 0
    rw [show (-z, x) = -(z, (0 : B)) + (0, x) by simp,
      map_add, map_neg, show g i (z, (0 : B)) = eb z i from (heb z i).symm]
    change -(eb (eb.symm (fun j : b => g j (0, x))) i) + g i (0, x) = 0
    rw [eb.apply_symm_apply, neg_add_cancel]
  obtain ⟨eW, heW⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let q : U →ₗ[F] B := (bW.constr F fun i : w => (c i).2).comp eW
  let π : Mat × B →ₗ[F] B := LinearMap.snd F Mat B - q.comp (ρ.comp (LinearMap.fst F Mat B))
  have hwkill (i : w) : π (c i) = 0 := by
    have he : eW (v i) = bW i := by
      rw [← show (bW i : U) = v i from Basis.coe_span_apply hwlin i]
      exact LinearMap.congr_fun heW (bW i)
    change (c i).2 - (bW.constr F fun j : w => (c j).2) (eW (v i)) = 0
    rw [he, Basis.constr_basis, sub_self]
  have hπ (x y : B) : π (ι₁ x * ι₂ y) = x * y := by
    change x * y - q (ρ ((β₁ x : Mat) * β₂ y)) = x * y
    rw [hrow _ _ (β₁ x).2, map_zero, sub_zero]
  let u := (w ∪ a ∪ b)ᶜ
  have hrk : algebraRank F B ≤ u.card := by
    apply bilinearRank_le_of_sum u (fun i => (f i).comp ι₁) (fun i => (g i).comp ι₂) (fun i => π (c i))
    intro x y
    change x * y = ∑ i ∈ u, (f i (ι₁ x) * g i (ι₂ y)) • π (c i)
    calc
      x * y = π (ι₁ x * ι₂ y) := (hπ x y).symm
      _ = ∑ i : Fin r, (f i (ι₁ x) * g i (ι₂ y)) • π (c i) := by rw [h, map_sum]; simp only [map_smul]
      _ = _ := by
        symm
        apply sum_subset (subset_univ u)
        intro i _ hi
        have hi' : i ∈ w ∪ a ∪ b := Classical.byContradiction fun hn => hi (mem_compl.mpr hn)
        rcases mem_union.mp hi' with hi | hi
        · rcases mem_union.mp hi with hi | hi
          · rw [hwkill ⟨i, hi⟩, smul_zero]
          · rw [hk₁ x ⟨i, hi⟩, zero_mul, zero_smul]
        · rw [hk₂ y ⟨i, hi⟩, mul_zero, zero_smul]
  have hwa : Disjoint w a := disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hawt hj)) (mem_union_left _ hi)
  have hwab : Disjoint (w ∪ a) b := disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hbwa hj)) hi
  have hsize : u.card + (w.card + a.card + b.card) = r := by
    rw [← card_union_of_disjoint hwa, ← card_union_of_disjoint hwab]
    simp only [u, card_compl_add_card, Fintype.card_fin]
  have hdim := ρ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr firstRow_surjective, finrank_top] at hdim
  change finrank F U + finrank F V = finrank F Mat at hdim
  change algebraRank F B + (2 * finrank F Mat - 1) ≤ r
  omega

variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [IsSimpleRing A]

/-- A simple factor contributes at least twice its dimension minus one to the rank of a product. -/
theorem algebraRank_prod_simple_add_le :
    algebraRank F B + (2 * finrank F A - 1) ≤ algebraRank F (A × B) := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.out
  rw [e.toLinearEquiv.finrank_eq, ← algebraRank_congr (e.prodCongr (AlgEquiv.refl : B ≃ₐ[F] B)).toLinearEquiv
    (fun x y => map_mul (e.prodCongr (AlgEquiv.refl : B ≃ₐ[F] B)) x y)]
  exact matrix_factor_rank_add_le F D k B

end OpenTanuki
