import MatrixAlgebras.R017773.CubicStep
import MatrixAlgebras.R017773.TwoLift

/-! When parameter multiplication preserves the lifted span, the
degree-two space splits into blocks on the level sets of the parameter. -/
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

open MatrixAlgebras.R017773.TwoImage

lemma shifted (eq : Module.finrank K (secondSpan d v F.G) ≤ Module.finrank K (lifted d v))
    (w : ↥(code F)) : F.shift w.val ∈ code F := by
  obtain ⟨H⟩ := F.chain
  have sub := (show lifted d v ≤ F.step from le_sup_left).trans H.upper
  have e : lifted d v = (code F).map H.scale :=
    Submodule.eq_of_le_of_finrank_le sub ((Submodule.finrank_map_le _ _).trans eq)
  have mem : H.scale w.val ∈ lifted d v := e.symm ▸ Submodule.mem_map_of_mem w.property
  have yes := H.upper (show F.shift (H.scale w.val) ∈ F.step from
    (show (lifted d v).map F.shift ≤ F.step from le_sup_right)
      (Submodule.mem_map_of_mem mem))
  obtain ⟨g,hg,he⟩ := yes
  have same : g = F.shift w.val := by
    funext i
    change _ = F.param i * w.val i
    by_cases hi : i ∈ F.G
    · let t := F.t i / (H.a ⬝ᵥ point d v i)
      apply mul_left_cancel₀ (div_ne_zero ((F.mem i).mp hi) (H.weight_ne i hi))
      exact (congrFun he i).trans (mul_left_comm (F.param i) t _)
    rw [outside F w i hi,mul_zero]
    exact outside F ⟨g,hg⟩ i hi
  exact same ▸ hg

structure Pivots where
  I : Support 21
  sub : I ⊆ F.G
  size : I.card = Module.finrank K (code F)
  det : ∀ w : ↥(code F), (∀ i ∈ I, w.val i = 0) → w = 0
  choose : ∀ i ∈ I, ∃ w : ↥(code F), w.val i = 1 ∧ ∀ j ∈ I, j ≠ i → w.val j = 0

set_option linter.unusedSectionVars false in
lemma pivots : Nonempty F.Pivots := by
  let f (i : Fin 21) := (LinearMap.proj i).comp (code F).subtype
  have inj (w : ↥(code F)) (hw : ∀ i ∈ F.G, f i w = 0) : w = 0 := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ F.G
    · exact hw i hi
    exact outside F w i hi
  obtain ⟨I,hi,sz,e,he⟩ := exists_eval_basis_in _ _ inj
  refine ⟨⟨I,hi,sz,?_,?_⟩⟩
  · intro w hw
    apply e.injective
    rw [map_zero]
    funext i
    rw [he]
    exact hw _ i.property
  intro i hi
  let x := fun j : ↥I => if j.val = i then (1 : K) else 0
  obtain ⟨w,hw⟩ := e.surjective x
  have h (j : ↥I) : w.val j.val = x j := by
    rw [← hw,he]
    rfl
  refine ⟨w,(h ⟨i,hi⟩).trans (ite_eq_left rfl),fun j hj ne => ?_⟩
  exact (h ⟨j,hj⟩).trans (ite_eq_right ne)

namespace Pivots
variable {F} (P : F.Pivots)

lemma concentrated (eq : Module.finrank K (secondSpan d v F.G) ≤ Module.finrank K (lifted d v))
    (i) (hi : i ∈ P.I) : ∃ w : ↥(code F), w.val i = 1 ∧
      (∀ j ∈ P.I, j ≠ i → w.val j = 0) ∧
      ∀ j, w.val j ≠ 0 → F.param j = F.param i := by
  obtain ⟨w,hw,h⟩ := P.choose i hi
  have e : F.shift w.val - F.param i • w.val = 0 := by
    have mem := (code F).sub_mem (F.shifted eq w) ((code F).smul_mem (F.param i) w.property)
    refine congrArg Subtype.val (P.det ⟨_,mem⟩ ?_)
    intro j hj
    change F.param j * w.val j - F.param i * w.val j = 0
    by_cases he : j = i
    · rw [he,sub_self]
    rw [h j hj he,mul_zero,mul_zero,sub_zero]
  refine ⟨w,hw,h,fun j hj => mul_right_cancel₀ hj ?_⟩
  exact congrFun (sub_eq_zero.mp e) j

set_option linter.unusedSectionVars false in
lemma distinct {i j} (hi : i ∈ P.I) (hj : j ∈ P.I) (ne : i ≠ j) :
    U d j ∉ K ∙ U d i := by
  obtain ⟨w,hw,h⟩ := P.choose j hj
  rintro prop
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp prop
  rw [proportional F w (P.sub hi) (P.sub hj) hc,h _ hi ne,mul_zero] at hw
  exact zero_ne_one hw

variable [CharZero K]

lemma two (none : noAtom d) {i j} (hi : i ∈ P.I) (hj : j ∈ P.I) (ne : i ≠ j)
    (eq : F.param j = F.param i) (L : Support 21) (sub : L ⊆ F.G)
    (same : ∀ k ∈ L, F.param k = F.param i) : L.card ≤ 2 := by
  by_contra! big
  let S := insert j L
  have sub' : S ⊆ F.G := insert_subset (P.sub hj) sub
  have h : 3 ≤ S.card := le_trans big (card_le_card (subset_insert _ _))
  have same' : ∀ k ∈ S, F.param k = F.param i := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h'
    · exact eq
    exact same _ h'
  exact P.distinct hi hj ne (F.group_ranks none i (P.sub hi) S sub' h same' _ (mem_insert_self _ _))

end Pivots

end Pair

end
end MatrixAlgebras.R017773.CubicCode

