import MatrixAlgebras.R017773.ClassFinish
import MatrixAlgebras.R017773.Quadrics

/-! Generic choices on the atom plane. Make the ranks of all quadratic
evaluations locally maximal in one transverse direction, retaining the
projection rank and row separation. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)

def Stable : Prop := ∀ I, ∀ᶠ t in 𝓝 (0 : K),
  Module.finrank K (Quadrics.values d I (path P Q t)).range ≤
    Module.finrank K (Quadrics.values d I P.v).range

lemma avoid_submodule (U : Submodule K (Vec 3 K)) :
    ∀ᶠ t in 𝓝[≠] (0 : K), path P Q t ∈ U → P.v ∈ U ∧ Q.v ∈ U := by
  by_cases h : ∃ a, path P Q a ∈ U
  · obtain ⟨a,ha⟩ := h
    have ne : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ a := by
      by_cases h' : a = 0
      · subst a; exact self_mem_nhdsWithin
      exact (eventually_ne_nhds (Ne.symm h')).filter_mono nhdsWithin_le_nhds
    filter_upwards [ne] with t ht
    intro h
    have hq : Q.v ∈ U := by
      have he := U.sub_mem h ha
      rw [path,path,add_sub_add_left_eq_sub,← sub_smul] at he
      simpa [sub_ne_zero.mpr ht] using U.smul_mem (t-a)⁻¹ he
    exact ⟨by simpa [path] using U.sub_mem ha (U.smul_mem a hq),hq⟩
  exact Eventually.of_forall fun t ht => (h ⟨t,ht⟩).elim

lemma strong_near (hn : Q.v ∉ K ∙ P.v) :
    ∀ᶠ t in 𝓝[≠] (0 : K), ∀ h : Valid P Q t, (move P Q t h).Strong := by
  have good := eventually_all.mpr (fun I => avoid_submodule P Q (Line.obstruction d I))
  filter_upwards [good] with t h
  intro hv
  apply Line.Setup.strong
  intro I hi z hz
  obtain ⟨p,q⟩ := h I hi
  obtain ⟨a,b,he⟩ := plane_span P.ns P.nv hn P.sv Q.sv (show s ⬝ᵥ z = 0 from hz)
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a p) (Submodule.smul_mem _ b q)

def Fixed (d : SquareAlgorithm K 21) (I L : Support 21) (w : Vec 3 K) : Prop :=
  (∀ C, (∀ i ∈ I, gammaForm d i C = 0) → C *ᵥ w = 0) ∧ (∀ k ∈ L, V d k *ᵥ w = 0)

def Clean : Prop :=
  ∀ (I L : Support 21) (i : Fin 21),
    (∀ w, Fixed d I L w → V d i *ᵥ w ∈ K ∙ P.v) →
    ∀ w, Fixed d I L w → V d i *ᵥ w = 0

lemma clean_near (hn : Q.v ∉ K ∙ P.v) :
    ∀ᶠ t in 𝓝[≠] (0 : K), ∀ h : Valid P Q t, Clean (move P Q t h) := by
  have each (I L : Support 21) (i : Fin 21) : ∀ᶠ t in 𝓝[≠] (0 : K),
      (∀ w, Fixed d I L w → V d i *ᵥ w ∈ K ∙ path P Q t) →
      ∀ w, Fixed d I L w → V d i *ᵥ w = 0 := by
    by_cases zero : ∀ w, Fixed d I L w → V d i *ᵥ w = 0
    · exact Eventually.of_forall fun _ _ => zero
    push Not at zero
    obtain ⟨w,hw,nw⟩ := zero
    filter_upwards [avoid_submodule P Q (K ∙ (V d i *ᵥ w))] with t ht
    intro h
    obtain ⟨p,q⟩ := ht (Extras.reverse_line nw (h w hw))
    exact (hn (Submodule.mem_span_singleton_trans q (Extras.reverse_line P.nv p))).elim
  filter_upwards [eventually_all.mpr (fun I => eventually_all.mpr
    (fun L => eventually_all.mpr (each I L)))] with t ht
  exact fun _ I L i => ht I L i

variable [CompleteSpace K] {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

theorem exists_stable (hp : Rich A P) (hn : Q.v ∉ K ∙ P.v) :
    ∃ R : Setup d A.y, Rich A R ∧ R.Strong ∧ Q.v ∉ K ∙ R.v ∧ Stable R Q ∧ Clean R := by
  have near : ∀ᶠ t in 𝓝[≠] (0 : K), ∃ h : Valid P Q t,
      Rich A (move P Q t h) ∧ (move P Q t h).Strong ∧ Clean (move P Q t h) := by
    filter_upwards [((valid_near P Q).and (rich_near A P Q hp)).filter_mono
      nhdsWithin_le_nhds,strong_near P Q hn,clean_near P Q hn] with t h h' h''
    exact ⟨h.1,h.2 h.1,h' h.1,h'' h.1⟩
  obtain ⟨U,op,hU,sub⟩ := mem_nhdsWithin.mp near
  have ne : (U ∩ ({0}ᶜ : Set K)).Nonempty :=
    Filter.nonempty_of_mem (show U ∩ {0}ᶜ ∈ 𝓝[≠] (0 : K) from
      inter_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hU)) self_mem_nhdsWithin)
  obtain ⟨t,ht,loc⟩ := LocalRank.stable (fun I t => Quadrics.values d I (path P Q t))
    (fun I Z => (Quadrics.continuous_values d I Z).comp (path_continuous P Q))
    (U ∩ {0}ᶜ) (op.inter isOpen_compl_singleton) ne
  obtain ⟨hv,hr,hs,hc⟩ := sub ht
  refine ⟨_,hr,hs,independent_move P Q hn t hv,fun I => ?_,hc⟩
  have cg : Continuous (fun x => t + x) := by fun_prop
  have tg : Tendsto (fun x => t + x) (𝓝 0) (𝓝 t) := by simpa using cg.tendsto 0
  filter_upwards [tg.eventually (loc I)] with x h
  have eq : path (move P Q t hv) Q x = path P Q (t+x) := by
    change P.v + t • Q.v + x • Q.v = _
    rw [path,add_smul,add_assoc]
  rw [eq]
  exact h

section
variable {P Q : Setup d s}
open Quadrics in
theorem variation (hs : Stable P Q) (I : Support 21) (T : Mat K)
    (h : ∀ i ∈ I, form T (point d P.v i) (point d P.v i) = 0) :
    ∃ L : Mat K, ∀ i ∈ I, form L (point d P.v i) (point d P.v i) =
      form T (point d P.v i) (point d Q.v i) + form T (point d Q.v i) (point d P.v i) := by
  let g (t : K) (i : Fin 21) := if i ∈ I then form T (point d P.v i) (point d Q.v i) +
    form T (point d Q.v i) (point d P.v i) + t * form T (point d Q.v i) (point d Q.v i) else 0
  let F := fun t : K => Quadrics.values d I (path P Q t)
  have cont (L) : Continuous (fun t => F t L) :=
    (continuous_values d I L).comp (path_continuous P Q)
  have max : ∀ᶠ t in 𝓝 (0 : K), Module.finrank K (F t).range ≤ Module.finrank K (F 0).range := by
    rw [show F 0 = Quadrics.values d I P.v by simp [F]]
    exact hs I
  have cg : Continuous g := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ I
    · simp only [g,hi,ite_true]
      fun_prop
    · simp [g,hi]; exact continuous_const
  have eq (t) : F t T = t • g t := by
    funext i
    by_cases hi : i ∈ I
    · simp only [F,Quadrics.values,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,g,hi,ite_true,
        smul_eq_mul,eq_path]
      exact expansion T _ _ (h i hi) t
    · simp [F,Quadrics.values,g,hi]
  obtain ⟨L,hL⟩ := LocalRank.tangent F cont max g cg T eq
  refine ⟨L,fun i hi => ?_⟩
  simpa [F,Quadrics.values,g,hi] using congrFun hL i

end
end
end MatrixAlgebras.R017773.AtomProjection
