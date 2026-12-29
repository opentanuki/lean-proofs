import MatrixAlgebras.R017773.PlaneSpace

/-! If eight second factors all have proportional restrictions to
a row kernel, one output substitution leaves at most twelve labels
in the five-test rectangular model. -/
namespace MatrixAlgebras.R017773.PlaneSpace
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal MatrixAlgebras.R017773.Few
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {G : Support 21}

lemma pivot (d : SquareAlgorithm K 21) (hs : s ≠ 0) (n : G.card = 8) :
    ∃ j ∉ G, Nonempty (RectCut.EraseB (cycle d) s {j}) := by
  obtain ⟨j,hj,t,ht⟩ : ∃ j ∉ G, ∃ t : Vec 3 K, betaForm (cycle d) j (vecMulVec t s) ≠ 0 := by
    by_contra! no
    have sub : Gᶜ ⊆ Frame.labels (cycle (cycle d)) s := by
      intro i hi
      apply Frame.mem_labels.mpr
      intro z
      have he : beta (cycle d) (vecMulVec z s) i = 0 := no i (mem_compl.mp hi) z
      rw [Frame.eval_row,← dotProduct_mulVec] at he
      rw [cycle_U]
      exact he
    have le := (card_le_card sub).trans (Sections.eight le_rfl _ s hs)
    rw [card_compl,Fintype.card_fin,n] at le
    omega
  let c := betaForm (cycle d) j (vecMulVec t s)
  let edit : Mat K →ₗ[K] Mat K := {
    toFun B := B - (betaForm (cycle d) j B / c) • vecMulVec t s
    map_add' := by intros; simp only [map_add,add_div,add_smul]; abel
    map_smul' := by intros; simp only [map_smul,RingHom.id_apply,smul_sub,smul_eq_mul,
      mul_smul,mul_div_assoc] }
  refine ⟨j,hj,⟨edit,?_,?_⟩⟩
  · intro B z hz
    change (B - (betaForm (cycle d) j B / c) • vecMulVec t s) *ᵥ z = _
    rw [sub_mulVec,smul_mulVec,Frame.outer_mulVec,hz,zero_smul,smul_zero,sub_zero]
  intro B i hi
  obtain rfl := mem_singleton.mp hi
  change betaForm (cycle d) i (B - (betaForm (cycle d) i B / c) • vecMulVec t s) = 0
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]

lemma form_eq (S : RectCut.Axes s) (i : Fin 21) (C : Lift K) :
    RectCut.form S (cycle d) i C = beta d (S.into * C) i := by
  change (∑ b : Fin 2, C b ⬝ᵥ (U (cycle d) i *ᵥ (S.into *ᵥ Pi.single b 1))) = _
  simp only [cycle_U,Matrix.mulVec_single_one]
  simp only [Matrix.col_apply,beta,dotProduct,
    mulVec,Matrix.mul_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem independent [Infinite K] (hs : s ≠ 0) (n : G.card = 8) (i : Fin 21) :
    ∃ B : Mat K, (∀ z, s ⬝ᵥ (B *ᵥ z) = 0) ∧ beta d B i = 0 ∧ ∃ k ∈ G, beta d B k ≠ 0 := by
  obtain ⟨j,hj,⟨M⟩⟩ := pivot d hs n
  obtain ⟨S⟩ := RectCut.axes (s := s)
  by_contra! no
  have h := RectCut.thirteen S M (G := (insert j G)ᶜ) (RectCut.form S (cycle d) i) (by
    intro k hk
    rcases mem_insert.mp (not_not.mp (fun hn => hk (mem_compl.mpr hn))) with he|he
    · exact Or.inl (mem_singleton.mpr he)
    right
    intro C hc
    change RectCut.form _ _ _ _ = 0 at hc
    rw [form_eq] at hc ⊢
    exact no _ (fun z => by rw [← mulVec_mulVec,RectCut.column]) hc _ he)
  rw [card_compl,Fintype.card_fin,card_insert_of_notMem hj,n] at h
  omega

end
end MatrixAlgebras.R017773.PlaneSpace

