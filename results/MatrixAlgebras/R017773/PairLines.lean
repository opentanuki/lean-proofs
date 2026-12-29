import MatrixAlgebras.R017773.Simultaneous
import MatrixAlgebras.R017773.Alternatives

/-!
Two labels on the same projected line at a stable quadratic
evaluation either have proportional matrices or have all their
columns in that line. -/
namespace MatrixAlgebras.R017773.PairLines
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Quadrics Filter Topology
noncomputable section
set_option Elab.async false

variable {K : Type*} [NontriviallyNormedField K]
variable {r : ℕ} {d : SquareAlgorithm K r} {v : Vec 3 K} {i j : Fin r}

lemma one (p : point d v j ∈ K ∙ point d v i) :
    Module.finrank K (values d {i,j} v).range ≤ 1 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp p
  let f : ↥(values d {i,j} v).range →ₗ[K] K :=
    (LinearMap.proj i).comp (values d {i,j} v).range.subtype
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨_,T,rfl⟩ hz
    change values d {i,j} v T i = 0 at hz
    have hi : form T (point d v i) (point d v i) = 0 := by simpa [values] using hz
    apply Subtype.ext
    funext k
    by_cases h : k ∈ ({i,j} : Support r)
    · rcases mem_insert.mp h with rfl|h
      · exact hz
      obtain rfl := mem_singleton.mp h
      simp only [values,LinearMap.coe_mk,AddHom.coe_mk,mem_insert,mem_singleton,
        or_true,ite_true,Submodule.coe_zero,Pi.zero_apply]
      rw [← hc]
      simp [form,mulVec_smul,dotProduct_smul,smul_dotProduct,
        show point d v i ⬝ᵥ (T *ᵥ point d v i) = 0 from hi]
    simp only [values,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right h,Submodule.coe_zero,Pi.zero_apply]
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (Module.finrank_self K)

lemma line (hi : point d v i ≠ 0)
    (small : Module.finrank K (values d {i,j} v).range ≤ 1) :
    point d v j ∈ K ∙ point d v i := by
  by_contra h
  obtain ⟨u,hu,hu'⟩ := Conductor.dual hi h
  have hj : point d v j ≠ 0 := fun e => h (by rw [e]; exact Submodule.zero_mem _)
  obtain ⟨t,ht,ht'⟩ := Conductor.dual hj (fun e => h (Extras.reverse_line hi e))
  let f : ↥(values d {i,j} v).range →ₗ[K] K × K :=
    ((LinearMap.proj i).prod (LinearMap.proj j)).comp (values d {i,j} v).range.subtype
  have sur : Function.Surjective f := by
    rintro ⟨x,y⟩
    let M := x • vecMulVec t t + y • vecMulVec u u
    refine ⟨⟨_,M,rfl⟩,?_⟩
    change (values d {i,j} v M i, values d {i,j} v M j) = _
    simp [values,form,M,add_mulVec,smul_mulVec,Frame.outer_mulVec,hu,hu',ht,ht',
      dotProduct_smul,dotProduct_comm (point d v i) t,dotProduct_comm (point d v j) u]
  have le := (LinearMap.finrank_le_finrank_of_surjective sur).trans small
  rw [Module.finrank_prod,Module.finrank_self] at le
  omega

variable [CharZero K]

lemma moving (hs : Stable d v) (hi : point d v i ≠ 0)
    {c : K} (h : c • point d v i = point d v j)
    {w : Vec 3 K} (nw : point d w i ∉ K ∙ point d v i) :
    c • point d w i = point d w j := by
  obtain ⟨u,hu,hu'⟩ := Conductor.dual hi nw
  let b := u ⬝ᵥ point d w j
  have near : ∀ᶠ t in 𝓝 (0 : K), Module.finrank K (values d {i,j} (v+t • w)).range ≤ 1 := by
    have path : Continuous (fun t : K => v + t • w) := by fun_prop
    have p := path.tendsto 0
    simp only [zero_smul,add_zero] at p
    exact (p.eventually (hs {i,j})).mono fun _ hle =>
      hle.trans (one (Submodule.mem_span_singleton.mpr ⟨c,h⟩))
  have twice : ∀ᶠ t in 𝓝 (0 : K),
      Module.finrank K (values d {i,j} (v+(2*t) • w)).range ≤ 1 := by
    have path : Continuous (fun t : K => 2*t) := by fun_prop
    have p := path.tendsto 0
    rw [mul_zero] at p
    exact p.eventually near
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨one,two⟩,nt⟩ := (((near.and twice).filter_mono nhdsWithin_le_nhds).and nz).exists
  have e (k : K) (nk : k ≠ 0)
      (hh : Module.finrank K (values d {i,j} (v+k • w)).range ≤ 1) :
      b • point d v i + k • (b • point d w i) = c • point d v i + k • point d w j := by
    have lin (l) : point d (v+k • w) l = point d v l + k • point d w l := by
      rw [point,mulVec_add,mulVec_smul]; rfl
    have hk : u ⬝ᵥ point d (v+k • w) i = k := by
      rw [lin,dotProduct_add,dotProduct_smul,hu,hu',smul_eq_mul,mul_one,zero_add]
    have hn : point d (v+k • w) i ≠ 0 := fun he => nk (hk.symm.trans (by rw [he,dotProduct_zero]))
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (line hn hh)
    have ab : a = b := by
      have he := congrArg (u ⬝ᵥ ·) ha
      rw [dotProduct_smul,hk,lin,← h,dotProduct_add,dotProduct_smul,dotProduct_smul,hu,smul_zero,
        zero_add,smul_eq_mul,smul_eq_mul,mul_comm k] at he
      exact mul_right_cancel₀ nk he
    rwa [lin,lin,← h,ab,smul_add,smul_comm b k] at ha
  have he := congrArg₂ (· - ·) (e _ (mul_ne_zero two_ne_zero nt) two) (e t nt one)
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← sub_smul,← sub_smul,
    two_mul,add_sub_cancel_left] at he
  have bw := smul_right_injective _ nt he
  have cb := add_right_cancel ((e t nt one).trans (by rw [bw]))
  have bc : b = c := smul_left_injective K hi cb
  rwa [← bc]

theorem proportional (hs : Stable d v) (hi : point d v i ≠ 0)
    {c : K} (h : c • point d v i = point d v j)
    {w : Vec 3 K} (nw : point d w i ∉ K ∙ point d v i) :
    c • U d i = U d j := by
  apply Matrix.ext_of_mulVec_single
  intro a
  let z : Vec 3 K := Pi.single a 1
  rw [smul_mulVec]
  by_cases hz : point d z i ∈ K ∙ point d v i
  · have n : point d (w + z) i ∉ K ∙ point d v i := by
      intro he
      apply nw
      have sub := (K ∙ point d v i).sub_mem he hz
      simpa only [point,mulVec_add,add_sub_cancel_right] using sub
    have eq := moving hs hi h n
    have eq' := moving hs hi h nw
    simp only [point,mulVec_add,smul_add] at eq eq'
    exact add_left_cancel (eq'.symm ▸ eq)
  exact moving hs hi h hz

theorem common (hs : Stable d v) (hi : point d v i ≠ 0) (hj : point d v j ≠ 0)
    (par : point d v j ∈ K ∙ point d v i) (ind : U d j ∉ K ∙ U d i) :
    (∀ w, U d i *ᵥ w ∈ K ∙ point d v i) ∧ ∀ w, U d j *ᵥ w ∈ K ∙ point d v i := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp par
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (Extras.reverse_line hj par)
  constructor
  · intro w
    by_contra hn
    exact ind (Submodule.mem_span_singleton.mpr ⟨c,proportional hs hi hc hn⟩)
  intro w
  refine Submodule.mem_span_singleton_trans (y := point d v j) ?_ par
  by_contra hn
  have nt : t ≠ 0 := fun h => hi (ht.symm.trans (by rw [h,zero_smul]))
  apply ind
  exact Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [← proportional hs hj ht hn,inv_smul_smul₀ nt]⟩

end
end MatrixAlgebras.R017773.PairLines

