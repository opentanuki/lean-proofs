import MatrixAlgebras.R017773.AtomPencil

/-! Two independent second-conductor words induce a pair of operators
with jointly surjective image. Some single input therefore gives two
independent outputs. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
set_option synthInstance.maxSize 512
abbrev Op (K : Type*) [Field K] := Vec 3 K →ₗ[K] Vec 3 K

def Jointly (L M : Op K) : Prop := ∀ y, ∃ v w, y = L v - M w

lemma disjoint_at {L M : Op K} (sur : Jointly L M) {u : Vec 3 K} (hu : L u ≠ 0)
    (free : ∀ c : K, ∃ v, M v ≠ c • L v) : ∃ t, L t ≠ 0 ∧ M t ∉ K ∙ L t := by
  by_contra! h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h u hu)
  let N := M - c • L
  have nu : N u = 0 := sub_eq_zero.mpr hc.symm
  have line (v) (nz : N v ≠ 0) : L v ∈ K ∙ N v := by
    by_cases h' : L v = 0
    · rw [h']; exact Submodule.zero_mem _
    exact Extras.reverse_line nz (Submodule.sub_mem _ (h v h')
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (L v))))
  have incl (v) (nz : N v ≠ 0) : N v ∈ K ∙ L u := by
    have h' := line (u+v) (by rwa [map_add,nu,zero_add])
    rw [map_add,map_add,nu,zero_add] at h'
    apply Extras.reverse_line hu
    simpa using Submodule.sub_mem _ h' (line v nz)
  obtain ⟨v,hv⟩ := free c
  have nz : N v ≠ 0 := sub_ne_zero.mpr hv
  have here (w) (hw : N w ≠ 0) := Submodule.mem_span_singleton_trans (line w hw) (incl w hw)
  have all (w) : L w ∈ K ∙ L u := by
    by_cases h' : N w = 0
    · have h'' := here (w+v) (by rwa [map_add,h',zero_add])
      rw [map_add] at h''
      simpa using Submodule.sub_mem _ h'' (here v nz)
    exact here w h'
  obtain ⟨y,_,hy⟩ := Internal.perpendicular (a := L u) hu
  obtain ⟨w,t,eq⟩ := sur y
  have h' : N t ∈ K ∙ L u := by
    by_cases h' : N t = 0
    · rw [h']; exact Submodule.zero_mem _
    exact incl t h'
  have mt : M t ∈ K ∙ L u := by
    change M t - c • L t ∈ K ∙ L u at h'
    simpa using Submodule.add_mem _ h' (Submodule.smul_mem _ c (all t))
  exact hy (eq ▸ Submodule.sub_mem _ (all w) mt)

lemma jointly (hn : Q.v ∉ K ∙ P.v) {Z W : ↥P.Z} (sur : Function.Surjective (pair P Z W)) :
    Jointly (operator P Q Z) (operator P Q W) := by
  intro y
  obtain ⟨M,rfl⟩ := readout_surj P Q hn y
  obtain ⟨⟨u,v⟩,rfl⟩ := sur M
  exact ⟨u,v,map_sub (readout P Q) _ _⟩

lemma wide (esc : Escapes P) (hn : Q.v ∉ K ∙ P.v) {Z W : ↥P.Z}
    (ind : Independent P Z W) (sur : Function.Surjective (pair P Z W)) :
    ∃ t, operator P Q Z t ≠ 0 ∧ operator P Q W t ∉ K ∙ operator P Q Z t := by
  obtain ⟨u,hu⟩ := escape P Q esc hn ind.first
  apply disjoint_at (jointly P Q hn sur) hu
  intro c
  have nz : W - c • Z ≠ 0 := fun he =>
    (ind.flip P Z W).ne (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp he).symm⟩)
  obtain ⟨v,hv⟩ := escape P Q esc hn nz
  refine ⟨v,fun h => hv ?_⟩
  have he : act P (W - c • Z) v = act P W v - c • act P Z v := by
    apply Subtype.ext
    funext i
    simp only [act_apply,Submodule.coe_sub,Submodule.coe_smul,Pi.sub_apply,Pi.smul_apply,
      Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
    ring
  change readout P Q (act P (W-c • Z) v) = _
  rw [he,map_sub,map_smul]
  exact sub_eq_zero.mpr h

end
end MatrixAlgebras.R017773.AtomProjection
