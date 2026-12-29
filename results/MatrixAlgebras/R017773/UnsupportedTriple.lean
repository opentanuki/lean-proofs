import MatrixAlgebras.R017773.Alternatives
import MatrixAlgebras.R017773.ProjectedClasses

/-!
A triple on a row line that does not support an atom forces
three-dimensional stationary projected row evaluations.
-/
namespace MatrixAlgebras.R017773.Unsupported
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.ProjectedStationary
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

structure Free : Prop where
  size : P.J.card = 18
  strong : P.Strong
  none : ¬ P.Jᶜ ∈ parts d 1

lemma no_kernel (h : Free P) : P.rows.ker = ⊥ := by
  classical
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra nx
  let B := vecMulVec x s
  have nb : B ≠ 0 := by
    obtain ⟨t,ht⟩ := Joint.normalize P.ns
    have a := (dotProduct_comm s t).trans ht
    intro e
    apply nx
    rw [← one_smul K x,← a,← Frame.outer_mulVec]
    exact (congrArg (fun M : Mat K => M *ᵥ t) e).trans (zero_mulVec _)
  let I := univ.filter fun i => beta d B i ≠ 0
  have hi : IsSupport d B I := fun i => by simp [I]
  have sub : I ⊆ P.Jᶜ := by
    intro i ji
    apply mem_compl.mpr
    intro e
    exact (hi i).mp ji ((P.row_apply x ⟨i,e⟩).symm.trans (congrFun hx ⟨i,e⟩))
  have size : P.Jᶜ.card = 3 := by rw [card_compl,Fintype.card_fin,h.size]
  have eq := eq_of_subset_of_card_le sub (size.le.trans (slice_weight d B I hi nb))
  rw [eq] at hi
  exact h.none ((mem_parts d 1 _).mpr ⟨size,B,hi⟩)

lemma three (h : Free P) : Module.finrank K P.Y = 3 := by
  have e := P.rows.finrank_range_add_finrank_ker
  rw [no_kernel P h,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at e
  exact e

lemma saturated (h : Free P) :
    Module.finrank K P.G = 3 ∧ Module.finrank K P.Z ≤ 4 ∧
    5 ≤ Module.finrank K (D d P.v) := by
  have h₁ := P.conductors
  have h₂ := P.shrink
  have h₃ := P.physical
  have h₄ := P.h_dim
  have h₅ := P.b_large
  rw [no_kernel P h,finrank_bot] at h₅
  have h₆ := h.size
  have hw := P.wedge_bound
  have hg : Module.finrank K P.Y ≤ Module.finrank K P.G := P.growth P.Y
  have hy := three P h
  have tight (hi : 4 ≤ Module.finrank K P.G ∨ 5 ≤ Module.finrank K P.Z) : False := by
    have hs := P.stable h.strong (by omega)
    have ht := Submodule.finrank_mono (P.embed_mem hs)
    rw [LinearMap.finrank_range_of_inj P.embed_inj] at ht
    have eq : P.embed.range = P.Y := by
      apply Submodule.eq_of_le_of_finrank_le (P.embed_mem hs)
      rw [LinearMap.finrank_range_of_inj P.embed_inj]
      omega
    have le := (Submodule.finrank_mono (P.scaled_growth hs eq)).trans
      (Submodule.finrank_map_le P.scaled P.Y)
    omega
  have ht : ¬ (4 ≤ Module.finrank K P.G ∨ 5 ≤ Module.finrank K P.Z) := tight
  omega

end
end MatrixAlgebras.R017773.Unsupported
