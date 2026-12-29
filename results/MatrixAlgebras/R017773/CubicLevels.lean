import MatrixAlgebras.R017773.CubicMotion
import MatrixAlgebras.R017773.TripleRigidity

/-! The groups of equal parameter and their possible multiplicities. -/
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

def Fixed (d : SquareAlgorithm K 21) (v : Vec 3 K) (i : Fin 21) : Prop := ∀ z, point d z i ∈ K ∙ point d v i

variable [CharZero K]

omit [CharZero K] in
lemma two_fixed (none : noAtom d) (s : Vec 3 K) (ns : s ≠ 0) (I : Support 21)
    (onLine : ∀ i ∈ I, ∀ z, point d z i ∈ K ∙ s) : I.card ≤ 2 := by
  by_contra! big
  obtain ⟨J,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ I.card from big)
  exact none ⟨J, TripleRigidity.columns ns J sz (fun i hi => onLine i (sub hi))⟩

lemma group_ranks (none : noAtom d) (i) (hi : i ∈ F.G)
    (L : Support 21) (sub : L ⊆ F.G) (big : 3 ≤ L.card)
    (same : ∀ j ∈ L, F.param j = F.param i) (j) (hj : j ∈ L) :
    U d j ∈ K ∙ U d i := by
  by_contra notProp
  have onLine (k) (hk : k ∈ L) := (F.parameter_iff hi (sub hk)).mp (same k hk).symm
  have fixed := (PairLines.common F.R.stable (F.R.nonzero i) (F.R.nonzero j)
    (onLine j hj) notProp).1
  have le := two_fixed none _ (F.R.nonzero i) L (by
    intro k hk z
    by_cases prop : U d k ∈ K ∙ U d i
    · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp prop
      unfold point
      rw [← hc,smul_mulVec]
      exact Submodule.smul_mem _ _ (fixed z)
    exact (PairLines.common F.R.stable (F.R.nonzero i) (F.R.nonzero k)
      (onLine k hk) prop).2 z)
  omega

namespace Chain
variable {F} (H : F.Chain)

def conic : Mat K := vecMulVec H.a H.c - vecMulVec H.b H.b

omit [IsAlgClosed K] [CharZero K] in
lemma value_conic (x : Vec 3 K) :
    Quadrics.form H.conic x x = (H.c ⬝ᵥ x) * (H.a ⬝ᵥ x) - (H.b ⬝ᵥ x)^2 := by
  rw [conic,Quadrics.form,sub_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm x H.a,
    dotProduct_comm x H.b,sq]

set_option linter.unusedSectionVars false in
lemma on_conic {i} (hi : i ∈ F.G) :
    Quadrics.form H.conic (point d v i) (point d v i) = 0 := by
  rw [H.value_conic,(H.values i hi).2,(H.values i hi).1]
  ring

lemma nontrivial : ¬ ∀ i j, H.conic i j + H.conic j i = 0 := by
  intro skew
  obtain ⟨x,hx⟩ := H.bijective.2 ![1,0,1]
  have ht : H.conic + H.conicᵀ = 0 := Matrix.ext skew
  have ev : Quadrics.form H.conic x x = 1 := by
    rw [H.value_conic,show H.c ⬝ᵥ x = 1 from congrFun hx 2,
      show H.a ⬝ᵥ x = 1 from congrFun hx 0,show H.b ⬝ᵥ x = 0 from congrFun hx 1]
    ring
  have e := congrArg (fun A : Mat K => x ⬝ᵥ (A *ᵥ x)) ht
  change x ⬝ᵥ ((H.conic + H.conicᵀ) *ᵥ x) = x ⬝ᵥ ((0 : Mat K) *ᵥ x) at e
  unfold Quadrics.form at ev
  rw [add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm x (x ᵥ* H.conic),
    ← dotProduct_mulVec,ev,zero_mulVec,dotProduct_zero,← two_mul,mul_one] at e
  exact two_ne_zero e

end Chain

lemma twenty [CompleteSpace K] (hz : Module.finrank K (Z d v) = 1) : F.G.card ≤ 20 := by
  by_contra! large
  have eq : F.G = univ := eq_univ_of_card _ (by
    have := F.G.card_le_univ
    simp only [Fintype.card_fin] at *
    omega)
  have : Nontrivial ↥(Z d v) := Module.finrank_pos_iff.mp (show 0 < Module.finrank K (Z d v) by omega)
  obtain ⟨B,nb⟩ := exists_ne (0 : ↥(Z d v))
  obtain ⟨H⟩ := F.chain
  exact H.nontrivial (Quadrics.no_conic d v F.R.stable F.R.nonzero F.R.covers B nb H.conic
    fun i _ => H.on_conic (i := i) (by rw [eq]; exact mem_univ i))

end Pair

end
end MatrixAlgebras.R017773.CubicCode

