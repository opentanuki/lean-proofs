import MatrixAlgebras.R017773.FlagFinish
import MatrixAlgebras.R017773.CubicDynamics
import MatrixAlgebras.R017773.ThreeGrowthFinish
namespace MatrixAlgebras.R017773.Moving
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option backward.isDefEq.respectTransparency false
noncomputable section
abbrev Col := Vec 3 ℂ
abbrev Idx := Fin 21
abbrev Space := Submodule ℂ Col
variable {d : SquareAlgorithm ℂ 21} {v w : Col} {i j : Idx}

lemma proper (x y : Col) : (ℂ ∙ x ⊔ ℂ ∙ y : Space) ≠ ⊤ := by
  intro e
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ x) (ℂ ∙ y)
  rw [e,finrank_top,show Module.finrank ℂ Col = 3 by simp [Col,Vec]] at dim
  have aux (z : Col) : Module.finrank ℂ (ℂ ∙ z) ≤ 1 := by
    by_cases hz : z = 0
    · rw [hz,Submodule.span_zero_singleton,finrank_bot]; decide
    exact (finrank_span_singleton hz).le
  have := aux x
  have := aux y
  omega

def Thin (T : Mat ℂ) (s : Col) : Prop := T ≠ 0 ∧ ∀ z, T *ᵥ z ∈ ℂ ∙ s

lemma ray_mem {T : Mat ℂ} (h : Thin T v) {L : Space} (hl : ∀ z, T *ᵥ z ∈ L) : v ∈ L := by
  obtain ⟨z,hz⟩ : ∃ z, T *ᵥ z ≠ 0 := by
    by_contra! all
    exact h.1 (Matrix.ext_of_mulVec_single (by intro i; rw [all,zero_mulVec]))
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (Extras.reverse_line hz (h.2 z))
  exact hc ▸ L.smul_mem c (hl z)

lemma row {T : Mat ℂ} (h : Thin T v) : ∃ f : Col, ∀ z : Col, f ⬝ᵥ z = 0 → T *ᵥ z = 0 := by
  have nv : v ≠ 0 := by
    intro e
    apply h.1
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec]
    simpa [e] using h.2 (Pi.single i 1)
  obtain ⟨a,ha⟩ := normalize nv
  refine ⟨a ᵥ* T,fun z hz => ?_⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h.2 z)
  rw [← dotProduct_mulVec,← hc,dotProduct_smul,ha,smul_eq_mul,mul_one] at hz
  rw [← hc,hz,zero_smul]

variable (M : Col →ₗ[ℂ] Mat ℂ)
lemma combine_two {a b x y : Col} (ha : Thin (M a) x) (hb : Thin (M b) y)
    (hy : y ∉ ℂ ∙ x) (L : Space) (la : a ∈ L) (lb : b ∈ L) (proper : L ≠ ⊤) :
    L = ℂ ∙ a ⊔ ℂ ∙ b := by
  have na : a ≠ 0 := fun e => ha.1 (by rw [e,map_zero])
  have nx : b ∉ ℂ ∙ a := by
    intro e
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
    apply hy
    apply ray_mem hb
    intro z
    rw [← hc,map_smul,smul_mulVec]
    exact (ℂ ∙ x).smul_mem _ (ha.2 _)
  have nb : b ≠ 0 := fun e => hb.1 (by rw [e,map_zero])
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ a) (ℂ ∙ b)
  rw [(Submodule.disjoint_span_singleton_of_notMem nx).eq_bot,finrank_bot,
    finrank_span_singleton na,finrank_span_singleton nb] at h
  symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr la))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr lb)))
  have lt := Submodule.finrank_lt proper
  rw [show Module.finrank ℂ Col = 3 by simp [Col,Vec]] at lt
  omega



/-- All nonzero matrices of rank at most one in a three-parameter
family containing an invertible matrix have images in the union of
two fixed proper subspaces. -/
lemma avoid (u : Col) (unit : Function.Injective (M u).mulVecLin) :
    ∃ L N : Space, L ≠ ⊤ ∧ N ≠ ⊤ ∧ ∀ s c, Thin (M c) s → s ∈ L ∨ s ∈ N := by
  by_cases ex : ∃ x a, Thin (M a) x
  swap
  · exact ⟨⊥,⊥,bot_ne_top,bot_ne_top,fun s c hc => (ex ⟨s,c,hc⟩).elim⟩
  obtain ⟨x,a,ha⟩ := ex
  by_cases ey : ∃ y b, Thin (M b) y ∧ y ∉ ℂ ∙ x
  swap
  · exact ⟨ℂ ∙ x ⊔ ℂ ∙ x,⊥,proper x x,bot_ne_top,fun s c hc =>
      Or.inl (by rw [sup_idem]; exact by_contra fun hn => ey ⟨s,c,hc,hn⟩)⟩
  obtain ⟨y,b,hb,hy⟩ := ey
  obtain ⟨f,hf⟩ := row ha
  obtain ⟨g,hg⟩ := row hb
  obtain ⟨z,nz,fz,gz⟩ := common_kernel (Placement.row f) (Placement.row g)
  have non : M u *ᵥ z ≠ 0 := fun e => nz (unit (e.trans (mulVec_zero (M u)).symm))
  let p := M u *ᵥ z
  refine ⟨ℂ ∙ x ⊔ ℂ ∙ y,ℂ ∙ p ⊔ ℂ ∙ p,proper _ _,proper _ _,fun s c hc => ?_⟩
  by_cases hs : p ∈ ℂ ∙ s
  · exact Or.inr (by rw [sup_idem]; exact Extras.reverse_line non hs)
  let L := (ℂ ∙ s).comap ((evaluate z).comp M)
  have la : a ∈ L := show M a *ᵥ z ∈ ℂ ∙ s by rw [hf z fz]; exact Submodule.zero_mem _
  have lb : b ∈ L := show M b *ᵥ z ∈ ℂ ∙ s by rw [hg z gz]; exact Submodule.zero_mem _
  have eq := combine_two M ha hb hy L la lb (fun e => hs
    (show u ∈ L by rw [e]; exact Submodule.mem_top))
  have lc : c ∈ L := hc.2 z
  rw [eq] at lc
  obtain ⟨a',ha',b',hb',e⟩ := Submodule.mem_sup.mp lc
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha'
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb'
  left
  apply ray_mem hc
  intro w
  rw [← e,map_add,map_smul,map_smul,add_mulVec,smul_mulVec,smul_mulVec]
  exact Submodule.mem_sup.mpr ⟨_,(ℂ ∙ x).smul_mem r (ha.2 w),_,(ℂ ∙ y).smul_mem t (hb.2 w),rfl⟩

end
end MatrixAlgebras.R017773.Moving

