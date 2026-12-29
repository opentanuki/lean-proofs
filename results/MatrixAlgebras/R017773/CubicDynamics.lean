import MatrixAlgebras.R017773.CubicStep
import MatrixAlgebras.R017773.TwoShared

/-! A one-dimensional relation space makes all motions synchronous. -/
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

open Classical
def moving : Support 21 := F.G.filter fun i => ¬ Fixed d v i

def still : Support 21 := F.G.filter fun i => Fixed d v i

set_option linter.unusedSectionVars false in
lemma mem_moving (i) : i ∈ F.moving ↔ i ∈ F.G ∧ ¬ Fixed d v i := mem_filter
set_option linter.unusedSectionVars false in
lemma mem_still (i) : i ∈ F.still ↔ i ∈ F.G ∧ Fixed d v i := mem_filter

lemma moves {i} (hi : i ∈ F.moving) : ∃ w z, F.motion w z i ≠ 0 := by
  by_contra! zero
  have h := (F.mem_moving i).mp hi
  exact h.2 fun z => (F.fixed_iff z h.1).mpr (fun w => zero w z)

lemma active {i w z} (hi : F.motion w z i ≠ 0) : i ∈ F.moving := by
  have hx := (F.mem i).mpr (left_ne_zero_of_mul hi)
  exact (F.mem_moving i).mpr ⟨hx,fun h => hi ((F.fixed_iff z hx).mp (h z) w)⟩

variable (le : Module.finrank K (residual d v) ≤ 1)

include le in
lemma master {i} {w z} (ne : F.motion w z i ≠ 0) :
    ∀ g ∈ residual d v, ∃ c : K, g = c • F.motion w z := by
  let f := F.motion w z
  have nf : f ≠ 0 := fun e => ne (congrFun e i)
  have sub : K ∙ f ≤ residual d v :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (F.in_kernel w z))
  have eq : K ∙ f = residual d v := Submodule.eq_of_le_of_finrank_le sub
    (by rw [finrank_span_singleton nf]; exact le)
  intro g hg
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ hg)
  exact ⟨c,hc.symm⟩

include le in
lemma master_ne {i w z} (ne : F.motion w z i ≠ 0) {j} (hj : j ∈ F.moving) :
    F.motion w z j ≠ 0 := by
  obtain ⟨a,b,nb⟩ := F.moves hj
  obtain ⟨c,hc⟩ := F.master le ne _ (F.in_kernel a b)
  rw [hc,Pi.smul_apply,smul_eq_mul] at nb
  exact right_ne_zero_of_mul nb

include le in
lemma related {i j} (hi : i ∈ F.moving) (hj : j ∈ F.moving) :
    ∃ c : K, c ≠ 0 ∧ ∀ w z, (F.dir (F.param j) w ⬝ᵥ point d z j) =
      c * (F.dir (F.param i) w ⬝ᵥ point d z i) := by
  obtain ⟨a,b,ni⟩ := F.moves hi
  have nj := F.master_ne le ni hj
  have ti := (F.mem i).mp ((F.mem_moving i).mp hi).1
  have tj := (F.mem j).mp ((F.mem_moving j).mp hj).1
  refine ⟨F.motion a b j * F.t i / (F.motion a b i * F.t j),
    div_ne_zero (mul_ne_zero nj ti) (mul_ne_zero ni tj),fun w z => ?_⟩
  obtain ⟨c,hc⟩ := F.master le ni _ (F.in_kernel w z)
  have ei := congrFun hc i
  have ej := congrFun hc j
  change F.t i * (F.dir (F.param i) w ⬝ᵥ point d z i) = c * F.motion a b i at ei
  change F.t j * (F.dir (F.param j) w ⬝ᵥ point d z j) = c * F.motion a b j at ej
  field_simp
  linear_combination F.motion a b i * ej - F.motion a b j * ei

include le in
lemma moving_split (outside : TwoImage.Avoid d v) :
    (∃ k : Vec 3 K, k ≠ 0 ∧ ∀ i ∈ F.moving, point d k i = 0) ∨
      ∀ i ∈ F.moving, Function.Injective (U d i).mulVecLin := by
  apply TwoImage.shared F.R outside
  · intro i hi j hj z hz
    obtain ⟨c,_,hc⟩ := F.related le hi hj
    apply (F.line_iff j ((F.mem_moving _).mp hj).1 _).mpr
    intro w
    rw [hc,(F.line_iff i ((F.mem_moving _).mp hi).1 _).mp hz w,mul_zero]
  intro i hi
  exact not_forall.mp ((F.mem_moving i).mp hi).2

end Pair

end
end MatrixAlgebras.R017773.CubicCode

