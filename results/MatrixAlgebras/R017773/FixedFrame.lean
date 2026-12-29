import MatrixAlgebras.R017773.FixedCase
namespace MatrixAlgebras.R017773.FixedCase
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.OneWord MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Vec 3 ℂ} {i j : Fin 21}

abbrev Col := Vec 3 ℂ
abbrev Idx := Fin 21

structure Frame (P : Setup d v) where
  k : Col
  nk : k ≠ 0
  plane : ∀ f : Col, (∀ i ∈ P.F.G, (f ᵥ* V d i) ᵥ* P.Q.A ∈ ℂ ∙ point d v i) → f ⬝ᵥ k = 0
  f : Col
  g : Col
  x : Col
  y : Col
  kf : k ⬝ᵥ f = 0
  kg : k ⬝ᵥ g = 0
  fx : f ⬝ᵥ x = 1
  fy : f ⬝ᵥ y = 0
  gx : g ⬝ᵥ x = 0
  gy : g ⬝ᵥ y = 1

theorem frame (P : Setup d v) (k : Col) (nk : k ≠ 0)
    (plane : ∀ f : Col, (∀ i ∈ P.F.G, (f ᵥ* V d i) ᵥ* P.Q.A ∈ ℂ ∙ point d v i) → f ⬝ᵥ k = 0) :
    Nonempty (Frame P) := by
  obtain ⟨f,nf,kf,_⟩ := common_kernel (Placement.row k) (Placement.row k)
  obtain ⟨g,kg,ng⟩ := Internal.perpendicular (a := k) nf
  have n : g ≠ 0 := fun e => ng (by rw [e]; exact Submodule.zero_mem _)
  obtain ⟨y,yf,yg⟩ := Conductor.dual nf ng
  obtain ⟨x,xg,xf⟩ := Conductor.dual n (show f ∉ ℂ ∙ g from fun h => ng (Extras.reverse_line nf h))
  exact ⟨⟨k,nk,plane,f,g,x,y,kf,kg,(dotProduct_comm _ _).trans xf,
    (dotProduct_comm _ _).trans yf,(dotProduct_comm _ _).trans xg,(dotProduct_comm _ _).trans yg⟩⟩

namespace Frame
variable {P : Setup d v} (R : Frame P)

def r (i : Idx) := (R.f ᵥ* V d i) ᵥ* P.Q.A
def s (i : Idx) := (R.g ᵥ* V d i) ᵥ* P.Q.A
def proj (i : Idx) : Col →ₗ[ℂ] Col where
  toFun u := (R.g ⬝ᵥ u) • R.r i - (R.f ⬝ᵥ u) • R.s i
  map_add' u w := by simp only [dotProduct_add,add_smul]; abel
  map_smul' c u := by simp [dotProduct_smul,mul_smul,smul_sub]

lemma repr {h : Col} (hk : h ⬝ᵥ R.k = 0) :
    ∃ a b : ℂ, h = a • R.f + b • R.g := by
  have nf : R.f ≠ 0 := by
    intro e
    have := R.fx
    simp [e] at this
  have ng : R.g ∉ ℂ ∙ R.f := by
    rintro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    have := R.gy
    rw [← ht,smul_dotProduct,R.fy,smul_zero] at this
    exact zero_ne_one this
  obtain ⟨u,hu⟩ := normalize R.nk
  exact decompose (show R.k ⬝ᵥ u ≠ 0 by rw [dotProduct_comm,hu]; exact one_ne_zero)
    R.kf R.kg nf ng ((dotProduct_comm _ _).trans hk)

lemma proj_generic (i : Idx) (hw : Ready d w) :
    R.proj i w ∈ ℂ ∙ point d w i := by
  obtain ⟨h,hn,hw',align⟩ := P.available hw
  have hk := R.plane h fun j hj => Submodule.mem_span_singleton_trans (align j) (P.fixed j hj w)
  obtain ⟨a,b,e⟩ := R.repr hk
  have hi := align i
  rw [e,add_vecMul,smul_vecMul,smul_vecMul,add_vecMul,smul_vecMul,smul_vecMul] at hi
  change a • R.r i + b • R.s i ∈ ℂ ∙ point d w i at hi
  rw [e,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hw'
  let L := ℂ ∙ point d w i
  by_cases ha : a = 0
  · have nb : b ≠ 0 := fun hb => hn (by rw [e,ha,hb,zero_smul,zero_smul,zero_add])
    rw [ha,zero_mul,zero_add] at hw'
    rw [ha,zero_smul,zero_add] at hi
    change (R.g ⬝ᵥ w) • R.r i - (R.f ⬝ᵥ w) • R.s i ∈ L
    rw [(mul_eq_zero.mp hw').resolve_left nb,zero_smul,zero_sub]
    exact L.neg_mem (L.smul_mem _ ((L.smul_mem_iff nb).mp hi))
  apply (L.smul_mem_iff ha).mp
  have eq : a • R.proj i w = (R.g ⬝ᵥ w) • (a • R.r i + b • R.s i) := by
    change a • ((R.g ⬝ᵥ w) • R.r i - (R.f ⬝ᵥ w) • R.s i) = _
    rw [smul_sub,smul_add,smul_comm a,smul_smul a,eq_neg_of_add_eq_zero_left hw',neg_smul,
      sub_neg_eq_add,smul_smul _ b,mul_comm b]
  rw [eq]
  exact L.smul_mem _ hi

end Frame
end
end MatrixAlgebras.R017773.FixedCase

