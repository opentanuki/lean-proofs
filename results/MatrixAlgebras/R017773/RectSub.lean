import MatrixAlgebras.R017773.RectCut

/-! Two independent substitutions in the second factor, and one
additional substitution in the third factor. -/
namespace MatrixAlgebras.R017773.RectCut
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.Few
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s a : Vec 3 K}
variable {I O : Support 21}
variable (P : Setup d s)

def read (i : Fin 21) : ↥P.Y →ₗ[K] K :=
  if hi : i ∈ P.J then (LinearMap.proj (⟨i,hi⟩ : P.J)).comp P.Y.subtype else 0

lemma read_apply (i : Fin 21) (hi : i ∈ P.J) (x : ↥P.Y) :
    read P i x = x.val ⟨i,hi⟩ := by simp [read,hi]

lemma choose_rows (hp : Separated P) (ha : a ≠ 0)
    (gone : ∀ i ∈ I, Gone d s a i) :
    ∃ T ⊆ P.J \ I, T.card = Module.finrank K P.Y ∧
      ∃ e : ↥P.Y ≃ₗ[K] (↥T → K), ∀ x (i : T), e x i = read P i.val x := by
  have inj (x : ↥P.Y) (h : ∀ i ∈ P.J \ I, read P i x = 0) : x = 0 := by
    obtain ⟨v,hv⟩ := x.property
    by_contra hx
    have hn : P.rows v ≠ 0 := by rw [hv]; exact fun eq => hx (Subtype.ext eq)
    obtain ⟨i,hi,out⟩ := hp v hn a ha
    have hm : i.val ∉ I := fun hI => out (gone _ hI _ P.sv)
    have he := h _ (mem_sdiff.mpr ⟨i.property,hm⟩)
    rw [read_apply P _ i.property,← hv] at he
    exact hi he
  exact exists_eval_basis_in _ _ inj

lemma erase_rows (ht : I ⊆ P.J) (e : ↥P.Y ≃ₗ[K] (↥I → K))
    (he : ∀ x (i : I), e x i = read P i.val x) : Nonempty (EraseB d s I) := by
  choose t ht' using fun j : I => (e.symm (Pi.single j 1)).property
  have eq (i j : I) : betaForm d i.val (vecMulVec (t j) s) = if i = j then 1 else 0 := by
    change beta d _ i.val = _
    rw [← P.row_apply _ ⟨i.val,ht i.property⟩,ht',← read_apply,← he,e.apply_symm_apply,
      Pi.single_apply]
  let edit : Mat K →ₗ[K] Mat K :=
    { toFun := fun B => B - ∑ i : I, betaForm d i.val B • vecMulVec (t i) s
      map_add' := by
        intros
        simp only [map_add,add_smul,sum_add_distrib]
        abel
      map_smul' := by
        intros
        simp only [map_smul,RingHom.id_apply,smul_sub,smul_sum,smul_eq_mul,mul_smul] }
  refine ⟨⟨edit,?_,?_⟩⟩
  · intro B z hz
    change (B - ∑ i : I, betaForm d i.val B • vecMulVec (t i) s) *ᵥ z = _
    rw [sub_mulVec,sum_mulVec]
    simp only [smul_mulVec,Frame.outer_mulVec,hz,zero_smul,smul_zero,sum_const_zero,sub_zero]
  · intro B i hi
    let k : I := ⟨i,hi⟩
    change betaForm d k.val (B - ∑ j : I, betaForm d j.val B • vecMulVec (t j) s) = 0
    simp [map_sum,eq]

lemma exists_pivot (d : SquareAlgorithm K 21) (ha : a ≠ 0) (ho : 9 ≤ O.card) :
    ∃ i ∈ O, ∃ z, gammaForm d i (vecMulVec a z) ≠ 0 := by
  by_contra! h
  have sub : O ⊆ Frame.labels (flip d) a := by
    intro i hi
    apply Frame.mem_labels.mpr
    intro z
    have hz : gamma d i (vecMulVec a z) = 0 := h i hi z
    rw [show U (flip d) i = (W d i)ᵀ from rfl,mulVec_transpose]
    unfold gamma at hz
    simp only [dotProduct,vecMul,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ hz
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [vecMulVec_apply]; ring
  have le := (card_le_card sub).trans (Sections.eight le_rfl _ a ha)
  omega

lemma erase_one {i : Fin 21} {z : Vec 3 K} (h : gammaForm d i (vecMulVec a z) ≠ 0) :
    Nonempty (EraseC d a {i}) := by
  let c := gammaForm d i (vecMulVec a z)
  let edit : Mat K →ₗ[K] Mat K :=
    { toFun := fun C => C - (gammaForm d i C / c) • vecMulVec a z
      map_add' := by intros; simp only [map_add,add_div,add_smul]; abel
      map_smul' := by intros; simp only [map_smul,RingHom.id_apply,smul_sub,
        smul_eq_mul,mul_smul,mul_div_assoc] }
  refine ⟨⟨edit,?_,?_⟩⟩
  · intro C u hu
    change u ᵥ* (C - (gammaForm d i C / c) • vecMulVec a z) = _
    rw [vecMul_sub,vecMul_smul,vecMul_vecMulVec,hu,zero_smul,smul_zero,sub_zero]
  · intro C j hj
    obtain rfl := mem_singleton.mp hj
    change gammaForm d j (C - (gammaForm d j C / c) • vecMulVec a z) = 0
    unfold c
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]

end
end MatrixAlgebras.R017773.RectCut
