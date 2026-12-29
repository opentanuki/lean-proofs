import MatrixAlgebras.R017773.CubicChain

/-! Motion on a cubic code is visible in the kernel of lifting.
If that kernel has dimension at most one, all moving labels have
the same inverse image of their projected line. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

namespace Pair
variable (F : Pair d v)

namespace Chain
variable {F} (H : F.Chain)

def quadratic (s t : K) : Vec 3 K :=
  H.c - (s+t) • H.b + (s*t) • H.a

lemma quad (s t : K) (i : Fin 21) (hi : i ∈ F.G) :
    H.quadratic s t ⬝ᵥ point d v i =
      (F.param i - s) * (F.param i - t) * (H.a ⬝ᵥ point d v i) := by
  rw [quadratic,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    (H.values i hi).2,(H.values i hi).1,smul_eq_mul,smul_eq_mul]
  ring

end Chain

lemma interp {i j k} (hi : i ∈ F.G) (hj : j ∈ F.G) (hk : k ∈ F.G)
    (nij : F.param i ≠ F.param j) (nik : F.param i ≠ F.param k) :
    ∃ u : Vec 3 K, u ⬝ᵥ point d v i ≠ 0 ∧ u ⬝ᵥ point d v j = 0 ∧ u ⬝ᵥ point d v k = 0 := by
  obtain ⟨H⟩ := F.chain
  refine ⟨H.quadratic (F.param j) (F.param k),?_,?_,?_⟩
  · rw [H.quad _ _ _ hi]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr nij) (sub_ne_zero.mpr nik)) (H.weight_ne i hi)
  · rw [H.quad _ _ _ hj,sub_self,zero_mul,zero_mul]
  · rw [H.quad _ _ _ hk,sub_self,mul_zero,zero_mul]

def motion (w : ↥F.relations) (z : Vec 3 K) : Fin 21 → K :=
  fun i => F.t i * (F.dir (F.param i) w ⬝ᵥ point d z i)

lemma in_kernel (w : ↥F.relations) (z : Vec 3 K) :
    F.motion w z ∈ residual d v := by
  obtain ⟨ha,ae⟩ := lift_combine F.R.generic.1 F.R.nonzero F.ha F.av w.val.1 z
  obtain ⟨hb,be⟩ := lift_combine F.R.generic.1 F.R.nonzero F.hb
    (t := fun i => F.t i * F.param i) F.bv w.val.2 z
  have e : F.motion w z = (fun i => w.val.1 ⬝ᵥ point d z i * F.t i) -
      (fun i => w.val.2 ⬝ᵥ point d z i * (F.t i * F.param i)) := by
    funext i
    change F.t i * ((w.val.1 - F.param i • w.val.2) ⬝ᵥ point d z i) = _ - _
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  rw [e]
  exact ⟨(lifted d v).sub_mem ha hb,LinearMap.mem_ker.mpr
    (by rw [map_sub,ae,be,F.relation_eq w,sub_self])⟩

lemma fixed_iff (z : Vec 3 K) {i} (hi : i ∈ F.G) :
    point d z i ∈ K ∙ point d v i ↔ ∀ w, F.motion w z i = 0 := by
  rw [F.line_iff _ hi]
  simp only [motion,mul_eq_zero, (F.mem i).mp hi,false_or]

end Pair

end
end MatrixAlgebras.R017773.CubicCode

