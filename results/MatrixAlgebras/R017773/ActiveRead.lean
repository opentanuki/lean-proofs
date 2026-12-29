import MatrixAlgebras.R017773.ActiveBasis
import MatrixAlgebras.R017773.ActiveBalanced

/-! At a moving probe, interpolate the coordinates of each
first-conductor test in the four fixed normalized tests. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

open MatrixAlgebras.R017773.External

variable {S : Support 21} (sub : S ⊆ F.still) (sz : S.card = 4)
  (inj : Set.InjOn F.param ↑S)
  (tests : ∀ t ∈ S, ∃ T, F.Normalized t T)

include sub sz inj tests in
lemma interpolate {T : Mat ℂ} (ht : T ∈ E d v) (j : Label) :
    (∑ t ∈ S, ratio d (F.cluster t) F.moving t j * gamma d t T) = gamma d j T := by
  classical
  choose g hg using (fun t : ↥S => tests t.val t.property)
  let read : ↥(E d v) →ₗ[ℂ] (↥S → ℂ) :=
    LinearMap.pi fun t => (gammaForm d t.val).comp (E d v).subtype
  let lift (x : ↥S → ℂ) : ↥(E d v) :=
    ⟨∑ t : ↥S, x t • g t,Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hg t).1⟩
  have identity (x : ↥S → ℂ) : read (lift x) = x := by
    funext a
    change gammaForm d a.val (∑ t : ↥S, x t • g t) = _
    rw [map_sum,sum_eq_single a]
    · rw [map_smul,smul_eq_mul,show gammaForm d a.val (g a) = 1 from (hg a).2.1,mul_one]
    · intro b _ ne
      have zero : gammaForm d a.val (g b) = 0 := by
        by_contra h
        exact ne (Subtype.ext (inj b.property a.property
          ((hg b).2.2.1 _ (sub a.property) h)))
      rw [map_smul,zero,smul_zero]
    · exact fun n => (n (mem_univ _)).elim
  have dim : Module.finrank ℂ (E d v) = Module.finrank ℂ (↥S → ℂ) := by
    rw [F.he,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,sz]
  have one := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr
    (show Function.Surjective read from fun x => ⟨_, identity x⟩)
  let x := read ⟨T,ht⟩
  have eq : ∑ t : ↥S, x t • g t = T := congrArg Subtype.val (one
    (show read (lift x) = read ⟨T,ht⟩ from identity x))
  rw [← sum_coe_sort S (fun t => ratio d (F.cluster t) F.moving t j * gamma d t T)]
  refine Eq.trans ?_ (congrArg (gammaForm d j) eq)
  rw [map_sum]
  apply sum_congr rfl
  intro t _
  rw [map_smul,smul_eq_mul,mul_comm (x t)]
  change _ = gamma d j (g t) * gamma d t.val T
  rw [(hg t).2.2.2.2]

def balancedValue (i t : Label) : Column :=
  ((F.param t - F.param i) * F.t t) • point d v t

include sub sz inj tests in
lemma balanced (i j : Label) :
    balance d S F.moving F.cluster j (F.balancedValue i) = F.balancedValue i j := by
  funext a
  let T := F.B a - F.param i • F.A a
  have ht : T ∈ E d v := by
    rw [← F.tests]
    exact Submodule.sub_mem _ (test_mem F.hb a) (Submodule.smul_mem _ _ (test_mem F.ha a))
  have value (t) : F.balancedValue i t a = gamma d t T := by
    change (_ * _) * point d v t a = gammaForm d t (F.B a - F.param i • F.A a)
    rw [map_sub,map_smul,smul_eq_mul,show gammaForm d t (F.B a) = _ from F.bv t a,
      show gammaForm d t (F.A a) = _ from F.av t a]
    ring
  simp only [balance,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,value]
  exact F.interpolate sub sz inj tests ht j

include sub sz inj tests in
lemma contradiction (custom : Custom d v) (move : F.moving.Nonempty) : False := by
  obtain ⟨i,hi⟩ := move
  obtain ⟨j,hj,ne⟩ := F.another hi
  have nz (t) (ht : t ∈ S) : ratio d (F.cluster t) F.moving t i ≠ 0 := by
    obtain ⟨T,h⟩ := tests t ht
    rw [← h.2.2.2.2]
    exact h.2.2.2.1 i hi
  apply F.locus_proper S sub sz inj hi hj nz
  apply custom
  let c := (F.param j - F.param i) * F.t j
  have nc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ne) ((F.mem j).mp ((F.mem_moving j).mp hj).1)
  refine ⟨c⁻¹ • F.balancedValue i,?_,?_,?_⟩
  · intro t _
    apply Submodule.smul_mem
    exact Submodule.smul_mem _ _ (show point d v t ∈ (U d t).mulVecLin.range from ⟨v,rfl⟩)
  · rw [map_smul,F.balanced sub sz inj tests,balancedValue,sub_self,zero_mul,zero_smul,smul_zero]
  · rw [map_smul,F.balanced sub sz inj tests,balancedValue,inv_smul_smul₀ nc]

end Pair

end
end MatrixAlgebras.R017773.CubicCode

