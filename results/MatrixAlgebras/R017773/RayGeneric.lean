import MatrixAlgebras.R017773.RayCover
import MatrixAlgebras.R017773.LocalRank

/-! The rank and separation conditions persist for all nearby samples
on a fixed projection line. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s)

def path (t : K) := P.v + t • Q.v

def Valid (t : K) : Prop :=
  path P Q t ≠ 0 ∧ ∀ i : P.J, P.u ⬝ᵥ point d (path P Q t) i.val ≠ 0

lemma path_continuous : Continuous (path P Q) := by unfold path; fun_prop

@[simp] lemma path_zero : path P Q 0 = P.v := by simp [path]

lemma point_continuous (i : Fin 21) : Continuous (fun t => point d (path P Q t) i) := by
  unfold point
  have := path_continuous P Q
  fun_prop

lemma valid_near : ∀ᶠ t in 𝓝 (0 : K), Valid P Q t := by
  apply Eventually.and
  · exact (path_continuous P Q).continuousAt.eventually_ne (by rw [path_zero]; exact P.nv)
  apply eventually_all.mpr
  intro i
  have h : Continuous (fun t => P.u ⬝ᵥ point d (path P Q t) i.val) := by
    have := point_continuous P Q i.val
    fun_prop
  exact h.continuousAt.eventually_ne (by rw [path_zero]; exact P.generic _ i.property)

def move (t : K) (hv : Valid P Q t) : Setup d s :=
  { P with
    v := path P Q t
    nv := hv.1
    sv := by rw [path,dotProduct_add,dotProduct_smul,P.sv,Q.sv,smul_zero,add_zero]
    active := fun i hi e => hv.2 ⟨i,hi⟩ (by dsimp; rw [e,dotProduct_zero])
    generic := fun i hi => hv.2 ⟨i,hi⟩ }

def project (z : Vec 3 K) : (Fin 3 → ↥P.Y) →ₗ[K] P.X where
  toFun f i := ∑ a, point d z i.val a * (f a).val i
  map_add' f g := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma rank_near [CompleteSpace K] :
    ∀ᶠ t in 𝓝 (0 : K), ∀ h : Valid P Q t,
      Module.finrank K P.G ≤ Module.finrank K (move P Q t h).G := by
  have h (f : Fin 3 → ↥P.Y) : Continuous (fun z => project P z f) := by
    apply continuous_pi
    intro i
    change Continuous (fun z => ∑ a, point d z i.val a * (f a).val i)
    unfold point
    fun_prop
  have near := LocalRank.lower (project P) h P.v
  have ht := (path_continuous P Q).tendsto 0
  rw [path_zero] at ht
  exact (ht.eventually near).mono fun _ hn _ => hn

lemma parallel_near :
    ∀ᶠ t in 𝓝 (0 : K), ∀ i j : Fin 21,
      Alignment.Parallel (point d (path P Q t) i) (point d (path P Q t) j) →
        Alignment.Parallel (point d P.v i) (point d P.v j) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hp : Alignment.Parallel (point d P.v i) (point d P.v j)
  · exact Eventually.of_forall fun _ _ => hp
  unfold Alignment.Parallel at hp
  push Not at hp
  obtain ⟨a,b,hn⟩ := hp
  let f (t : K) := point d (path P Q t) i a * point d (path P Q t) j b -
    point d (path P Q t) i b * point d (path P Q t) j a
  have hc : Continuous f := by
    have := point_continuous P Q i
    have := point_continuous P Q j
    unfold f
    fun_prop
  have he : f 0 ≠ 0 := by simp only [f,path_zero]; exact sub_ne_zero.mpr hn
  exact (hc.continuousAt.eventually_ne he).mono fun _ h hp => (h (sub_eq_zero.mpr (hp a b))).elim

lemma sep_near (h : Separated P) :
    ∀ᶠ t in 𝓝 (0 : K), ∀ hv : Valid P Q t, Separated (move P Q t hv) := by
  filter_upwards [parallel_near P Q] with t trans
  intro hv x hx a ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show P.rows x ≠ 0 from hx)
  obtain ⟨i,hi,out⟩ := h x hx _ (P.active _ j.property)
  by_contra! bad
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (bad j hj)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (bad i hi)
  apply out
  have par : Alignment.Parallel (point d P.v j.val) (point d P.v i.val) := by
    apply trans
    change Alignment.Parallel (point d (move P Q t hv).v j.val)
      (point d (move P Q t hv).v i.val)
    rw [← hb,← hc]
    intro u v
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨b,hb⟩ := Alignment.in_line par (P.active _ j.property)
  exact Submodule.mem_span_singleton.mpr ⟨b,hb.symm⟩

lemma independent_move (hn : Q.v ∉ K ∙ P.v) (t : K) (hv : Valid P Q t) :
    Q.v ∉ K ∙ (move P Q t hv).v := by
  intro h
  have hq : Q.v ≠ 0 := fun hq => hn (by rw [hq]; exact Submodule.zero_mem _)
  apply hn
  apply Extras.reverse_line P.nv
  have ha := Extras.reverse_line hq h
  have h' : P.v + t • Q.v ∈ K ∙ Q.v := ha
  simpa using Submodule.sub_mem (K ∙ Q.v) h'
    (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self Q.v))

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

lemma rich_near [CompleteSpace K] (hp : Rich A P) :
    ∀ᶠ t in 𝓝 (0 : K), ∀ hv : Valid P Q t, Rich A (move P Q t hv) := by
  filter_upwards [rank_near P Q,sep_near P Q hp.2] with t hr hs
  exact fun h => ⟨hp.1.trans (hr h),hs h⟩

end
end MatrixAlgebras.R017773.RayDimension
