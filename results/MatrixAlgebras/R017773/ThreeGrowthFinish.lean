import MatrixAlgebras.R017773.ThreeGrowthLines
import MatrixAlgebras.R017773.ThreeFinish

/-! Excluding fifteen first factors of rank one in a length-21
algorithm, and hence dimension three of the first conductor. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.Physical
noncomputable section

lemma code_tr {I : Type} (N : Labels I) :
    (code (tr N)).range = (code N).range := by
  have eq (C : Sq) : code (tr N) C = code N Cᵀ := by
    funext i
    simp only [code,LinearMap.coe_mk,AddHom.coe_mk,tr,transpose_apply]
    rw [sum_comm]
  ext x
  constructor
  · rintro ⟨T,rfl⟩
    exact ⟨_,(eq T).symm⟩
  · rintro ⟨T,rfl⟩
    exact ⟨Tᵀ,by rw [eq,transpose_transpose]⟩

lemma paid_tr (J : Finset Idx) (M N : Labels Idx) :
    paid J M (tr N) ↔ paid J M N := by
  unfold paid room amount
  rw [sub_tr,code_tr,mixed_range,mixed_range,code_tr]

lemma pay_input (d : SquareAlgorithm ℂ 21) (all : ∀ d' : SquareAlgorithm ℂ 21, Narrow.Restricted d')
    (J : Finset Idx) (sz : J.card = 6) (low : ∀ i ∈ Jᶜ, (U d i).rank ≤ 1) :
    paid J (U d) (V d) := by
  let d' := cycle (cycle (Few.flip d))
  have u : U d' = tr (U d) := by
    simp only [d',cycle_U,cycle_V]
    funext i
    ext a b
    rfl
  have w : W d' = tr (V d) := by
    simp only [d',cycle_W,cycle_U]
    funext i
    ext a b
    simp [tr,Few.flip,V,Tensor.rowMajorTranspose]
  have small : ∀ i ∈ Jᶜ, (U d' i).rank ≤ 1 := by
    intro i hi
    simpa [u,tr] using (show (U d' i).rank ≤ 1 by rw [u,tr,rank_transpose]; exact low i hi)
  have h := pay_output d' (all d') J sz small
  rwa [u,w,tr_tr,paid_tr] at h

theorem fewer (d : SquareAlgorithm ℂ 21) (all : ∀ d' : SquareAlgorithm ℂ 21, Narrow.Restricted d')
    (I : Finset (Fin 21)) (low : ∀ i ∈ I, (U d i).rank ≤ 1) : I.card < 15 := by
  by_contra! h
  obtain ⟨F,sub,sz⟩ := exists_subset_card_eq h
  have card : Fᶜ.card = 6 := by simp [card_compl,sz]
  have small : ∀ i ∈ (Fᶜ)ᶜ, (U d i).rank ≤ 1 := by
    rw [compl_compl]
    exact fun i hi => low i (sub hi)
  exact six d Fᶜ card small (pay_output d (all d) _ card small)
    (pay_input d all _ card small)

theorem exclude (d : SquareAlgorithm ℂ 21) (all : ∀ d' : SquareAlgorithm ℂ 21, Narrow.Restricted d')
    (v : Vec 3 ℂ) (R : Ready d v) (three : Module.finrank ℂ (D d v) = 3) : False := by
  obtain ⟨pattern,np⟩ := (all d).2.2.2 v R
  have five : Module.finrank ℂ (E d v) = 5 := by
    unfold Narrow.Pattern at pattern
    omega
  obtain ⟨I,big,small⟩ := ThreeActive.fifteen R np three five
  exact (fewer d all I small).not_ge big

theorem no_three (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) (R : Ready d v) :
    Module.finrank ℂ (D d v) ≠ 3 := exclude d Narrow.every v R

end
end MatrixAlgebras.R017773.ThreeGrowth
