import MatrixAlgebras.R017773.RayGeneric

/-! With fourteen active labels, any quadratic through the active
directions contains the full projective lines of at least two
distinct rank-two restrictions. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s)

def Entire (F : Mat K) (p q : Vec 3 K) : Prop := ∀ t : K, quad F (p + t • q) = 0

lemma quad_near (F : Mat K) (p q : Vec 3 K) :
    ∀ᶠ t in 𝓝[≠] (0 : K), quad F (p + t • q) = 0 → Entire F p q := by
  let a := quad F p
  let b := p ⬝ᵥ (F *ᵥ q) + q ⬝ᵥ (F *ᵥ p)
  let c := quad F q
  have form (t : K) : quad F (p + t • q) = a + t * (b + t * c) := by
    simp only [a,b,c,quad,mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,
      dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      intro h u
      rw [form,ha,hb,zero_add,zero_add,
        show c = 0 by simpa [form,ha,hb,ht] using h,mul_zero,mul_zero]
    have hc : Continuous (fun t => b + t * c) := by fun_prop
    have hn := hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using hb)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht nz
    change t ≠ 0 at nz
    rw [form,ha,zero_add]
    exact fun he => (mul_ne_zero nz ht he).elim
  have hc : Continuous (fun t => a + t * (b + t * c)) := by fun_prop
  have hn := hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using ha)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
  rw [form]
  exact fun he => (ht he).elim

lemma eq_path (i : Fin 21) (t : K) :
    point d (path P Q t) i = point d P.v i + t • point d Q.v i := by
  rw [point,path,mulVec_add,mulVec_smul]
  rfl

lemma quad_generic (F : Mat K) :
    ∀ᶠ t in 𝓝[≠] (0 : K), ∀ i : P.J,
      quad F (point d (path P Q t) i.val) = 0 →
        Entire F (point d P.v i.val) (point d Q.v i.val) := by
  apply eventually_all.mpr
  intro i
  simp_rw [eq_path]
  exact quad_near _ _ _

lemma align_shift {l p q : Vec 3 K} (h : Align l p q) (t : K) : Align l (p + t • q) q := by
  intro a
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,h a]
  ring

lemma path_live (full : Full P) {F : Mat K} (hf : Through P F)
    (i : P.J) (hi : i ∈ live P) (t : K) :
    quad F (point d (path P Q t) i.val) = 0 := by
  have hp : s ⬝ᵥ path P Q t = 0 := by
    rw [path,dotProduct_add,dotProduct_smul,P.sv,Q.sv,smul_zero,add_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed_live P full _ hi _ hp)
  rw [← hc,quad,mulVec_smul,dotProduct_smul,smul_dotProduct,
    show direction P i ⬝ᵥ (F *ᵥ direction P i) = 0 from
      hf _ ((rays_iff P _).mpr ⟨i,hi,rfl⟩),smul_zero,smul_zero]

lemma moment_quad (z : ↥P.Z) (F C : Mat K) :
    ∑ i : P.J, z.val.2 i * quad F (point d P.v i.val) * gammaForm d i.val C = 0 := by
  calc
    _ = ∑ a, ∑ b, F a b * ∑ i : P.J,
        point d P.v i.val a * (z.val.2 i * point d P.v i.val b) * gammaForm d i.val C := by
      simp only [quad,dotProduct,mulVec,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
    _ = 0 := by simp only [moment P z,mul_zero,sum_const_zero]

lemma moving (full : Full P) {F : Mat K} (hf : Through P F)
    (hi : LinearIndependent K (fun i : rest P => W d i.val))
    (t : K) (h : Valid P Q t) (z : ↥(move P Q t h).Z) (i : P.J) (hi' : z.val.2 i ≠ 0) :
    quad F (point d (path P Q t) i.val) = 0 := by
  let f : P.X := fun i => z.val.2 i * quad F (point d (path P Q t) i.val)
  have hv (i) (h : i ∈ live P) : f i = 0 := by simp only [f,path_live P Q full hf i h,mul_zero]
  have he := vanish_outside P hi f hv (moment_quad (move P Q t h) z F) i
  exact (mul_eq_zero.mp he).resolve_left hi'

variable [CompleteSpace K] {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

theorem obstruction (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (hq : Rich A Q) (hn : Q.v ∉ K ∙ P.v) (full : Full P)
    (big : 14 ≤ (live P).card) {F : Mat K} (hf : Through P F)
    (l : Vec 3 K) (hl : l ≠ 0) :
    ∃ i : P.J, Entire F (point d P.v i.val) (point d Q.v i.val) ∧
      ¬ Align l (point d P.v i.val) (point d Q.v i.val) := by
  have hi := tight A P Q hx hs hp hq hn full big
  have near := (valid_near P Q).and (rich_near A P Q hp)
  obtain ⟨t,⟨hv,hr⟩,hq'⟩ :=
    ((near.filter_mono nhdsWithin_le_nhds).and (quad_generic P Q F)).exists
  let R := move P Q t hv
  have hr' : Rich A R := hr hv
  have hj : R.J.card = 18 := full.labels
  obtain ⟨z,hz⟩ := z_nonzero R hj hr'.1
  have hy := ysmall A R hs (complement A R hx)
  have esc := escapes R z hy hr'.1 hr'.2 hz
  have hab := no_plane R Q z (independent_move P Q hn t hv) esc l hl
  push Not at hab
  obtain ⟨i,hi',hna⟩ := hab
  have he := hq' i (moving P Q full hf hi t hv z i hi')
  refine ⟨i,he,fun align => hna ?_⟩
  change Align l (point d (path P Q t) i.val) (point d Q.v i.val)
  rw [eq_path]
  exact align_shift align t

end
end MatrixAlgebras.R017773.RayDimension
