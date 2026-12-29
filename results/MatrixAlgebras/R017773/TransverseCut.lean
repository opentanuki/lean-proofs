import MatrixAlgebras.R017773.Transverse

/-! An extra label outside a common pair of planes is eliminable
because both its evaluation and its projected row use a single pivot. -/
namespace MatrixAlgebras.R017773.Transverse
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.Few
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {l w : Vec 3 K} {I : Support 21}

variable (E : Evaluations d l) {i : Fin 21}

def dualTest (j : E.Z) : Mat K := E.map.symm (Pi.single j 1)

lemma dual_eval (j k : E.Z) : beta d (dualTest E j) k.val = if k = j then 1 else 0 := by
  rw [← E.apply,dualTest,E.map.apply_symm_apply,Pi.single_apply]

lemma dual_away (j : E.Z) : ∀ k ∈ E.Z, k ≠ j.val → beta d (dualTest E j) k = 0 := by
  intro k hk ne
  exact (dual_eval E j ⟨k,hk⟩).trans (ite_eq_right fun he => ne (congrArg Subtype.val he))

lemma expansion (A : Mat K) (i : Fin 21) :
    beta d A i = ∑ k : E.Z, beta d A k.val * beta d (dualTest E k) i := by
  have eq : A = ∑ k : E.Z, beta d A k.val • dualTest E k := by
    apply E.map.injective
    funext j
    rw [map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    simp only [E.apply,dual_eval]
    simp
  change betaForm d i A = _
  conv_lhs => rw [eq,map_sum]
  exact sum_congr rfl fun k _ => map_smul _ _ _

lemma uniqueness (hl : l ≠ 0) (size : (outside d l).card = 13)
    (hi : i ∈ outside d l) (e : outside d l = outside (Few.flip d) w) (hw : w ≠ 0)
    {j k : E.Z} (hit : beta d (dualTest E j) i ≠ 0)
    (hit' : beta d (dualTest E k) i ≠ 0) : j = k := by
  let D := vecMulVec (w ᵥ* U (Few.flip d) i) (l ᵥ* U d i)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (lines E hl size hi j.property (dual_away E j) hit e hw)
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (lines E hl size hi k.property (dual_away E k) hit' e hw)
  have nq : q ≠ 0 := fun hz => hit' (by rw [← hq,hz,zero_smul]; exact map_zero (betaForm d i))
  by_contra ne
  have zero : beta d D j.val = 0 := by
    have eq := dual_away E k _ j.property (fun h => ne (Subtype.ext h))
    rw [← hq] at eq
    change betaForm d j.val (q • D) = 0 at eq
    rw [map_smul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left nq
  have eq := dual_eval E j j
  rw [ite_eq_left rfl,← hc] at eq
  change betaForm d j.val (c • D) = 1 at eq
  rw [map_smul,show betaForm d j.val D = 0 from zero,smul_zero] at eq
  exact zero_ne_one eq

lemma eliminate (hl : l ≠ 0) (size : (outside d l).card = 13)
    (hi : i ∈ outside d l \ E.Z) (e : outside d l = outside (Few.flip d) w) (hw : w ≠ 0) :
    ∃ d' : SquareAlgorithm K 21, i ∈ Frame.labels d' l ∧
      ∀ j, j ≠ i → U d' j = U d j := by
  classical
  obtain ⟨mem,ex⟩ := mem_sdiff.mp hi
  by_cases hit : ∃ k : E.Z, beta d (dualTest E k) i ≠ 0
  · obtain ⟨k,hk⟩ := hit
    let q := beta d (dualTest E k) i
    have prop (A : Mat K) : beta d A i = beta d A k.val * q := by
      rw [expansion E A i,sum_eq_single_of_mem k (mem_univ _)]
      intro j _ ne
      rw [not_ne_iff.mp (fun h => ne (uniqueness E hl size mem e hw h hk)),mul_zero]
    have val (c e : Fin 3) : V d i c e = V d k.val c e * q := by
      simpa [eval_row,← dotProduct_mulVec] using prop (vecMulVec (Pi.single e 1) (Pi.single c 1))
    obtain ⟨v,hv⟩ := (mem_outside d).mp (E.sub k.property)
    let s := b d l i v / b d l k.val v
    have lb (z) : b d l i z = s * b d l k.val z := by
      have h := (same E hl size mem k.property (dual_away E k) hk
        (z - (b d l k.val z / b d l k.val v) • v)).mp (by
          simp only [b,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,
            smul_eq_mul,div_mul_cancel₀ _ (show l ⬝ᵥ (U d k.val *ᵥ v) ≠ 0 from hv),sub_self])
      simp only [b,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
      unfold s b
      rw [sub_eq_zero.mp h]
      ring

    let f : Fin 21 → K := Pi.single i 1 - Pi.single k.val (s*q)
    have ne : i ≠ k.val := fun h => ex (h.symm ▸ k.property)
    have fi : f i ≠ 0 := by simp [f,ne]
    obtain ⟨d',he,rest⟩ := PlaneFirst.replace_pair (d := d)
      (U d i - s • U d k.val) (V d i) f i fi (by
        intro a b c e
        simp only [f,Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.single_apply,Matrix.sub_apply,
          Matrix.smul_apply,smul_eq_mul]
        simp [val]
        ring)
    refine ⟨d',Frame.mem_labels.mpr (fun z => ?_),rest⟩
    rw [he,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (lb z)
  push Not at hit
  have val (c e : Fin 3) : V d i c e = 0 := by
    have h := expansion E (vecMulVec (Pi.single e 1) (Pi.single c 1)) i
    simpa [eval_row,← dotProduct_mulVec,hit] using h
  obtain ⟨d',he,rest⟩ := PlaneFirst.replace_pair (d := d) 0 (V d i) (Pi.single i 1) i
    (by simp) (by intro a b c e; simp [Pi.single_apply,val])
  exact ⟨d',Frame.mem_labels.mpr (fun z => by rw [he,zero_mulVec,dotProduct_zero]),rest⟩

theorem seven (hl : l ≠ 0) (hw : w ≠ 0)
    (sub : I ⊆ Frame.labels d l) (zero : ∀ i ∈ I, W d i *ᵥ w = 0) :
    I.card ≤ 7 := by
  have sub' : I ⊆ Frame.labels (Few.flip d) w := by
    intro i hi
    apply Frame.mem_labels.mpr
    intro z
    rw [show U (Few.flip d) i = (W d i)ᵀ from rfl,dotProduct_mulVec,
      vecMul_transpose,zero _ hi,zero_dotProduct]
  by_contra! many
  have left := Sections.eight le_rfl d l hl
  have right := Sections.eight le_rfl (Few.flip d) w hw
  have eq := eq_of_subset_of_card_le sub (by omega)
  have eq' := eq_of_subset_of_card_le sub' (by omega)
  have h : outside d l = outside (Few.flip d) w := by unfold outside; rw [← eq,← eq']
  have sz : (outside d l).card = 13 := by
    rw [outside,card_compl,Fintype.card_fin]
    rw [eq] at many
    omega
  obtain ⟨E⟩ := evaluations d hl
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (outside d l \ E.Z).card by
    rw [card_sdiff_of_subset E.sub,sz,E.size]; decide)
  obtain ⟨d',hi',rest⟩ := eliminate E hl sz hi h hw
  have miss : i ∉ I := fun hm => mem_compl.mp (mem_sdiff.mp hi).1 (sub hm)
  have sub'' : insert i I ⊆ Frame.labels d' l := by
    apply insert_subset hi'
    intro j hj
    apply Frame.mem_labels.mpr
    intro z
    rw [rest j (fun h => miss (h ▸ hj))]
    exact Frame.mem_labels.mp (sub hj) z
  have hh := (card_le_card sub'').trans (Sections.eight le_rfl _ _ hl)
  rw [card_insert_of_notMem miss] at hh
  omega

end
end MatrixAlgebras.R017773.Transverse

