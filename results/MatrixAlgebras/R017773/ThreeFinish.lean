import MatrixAlgebras.R017773.ThreeKernel
import MatrixAlgebras.R017773.ThreeProjection
namespace MatrixAlgebras.R017773.ThreeActive
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} {i j : Fin 21}

namespace Stage
variable (P : Stage d v)

include P in
lemma word {C : Triple ℂ} (hC : C ∈ D d v) (u z : Vec 3 ℂ) :
    ∃ w, Lifting.eval d v w = (fun b => z b • combine (C := C) u) ∧
      ∀ k, w k ≠ 0 ↔ k ∈ support d C ∧ u ⬝ᵥ point d z k ≠ 0 := by
  obtain ⟨t,ht⟩ := (first_iff d v P.R.nonzero C).mp hC
  refine ⟨_,(Lifting.lift_combine P.R.generic.1 P.R.nonzero hC ht u z).2,fun k => ?_⟩
  have act : k ∈ support d C ↔ t k ≠ 0 := by
    rw [mem_support]
    constructor
    · rintro ⟨a,ha⟩
      rw [ht] at ha
      exact (mul_ne_zero_iff.mp ha).1
    · intro hn
      obtain ⟨a,ha⟩ := nonzero_coord (P.R.nonzero k)
      exact ⟨a,by rw [ht]; exact mul_ne_zero hn ha⟩
  rw [mul_ne_zero_iff,act,and_comm]

lemma relation (hi : i ∈ P.G) (hj : j ∈ P.G)
    (dist : point d v j ∉ ℂ ∙ point d v i)
    {z : Vec 3 ℂ} (move : point d z i ∉ ℂ ∙ point d v i) :
    ∃ t ∈ (Lifting.eval d v).ker, t i ≠ 0 ∧ t j = 0 ∧ ∀ k, t k ≠ 0 → k ∈ P.G := by
  obtain ⟨C,hC,ci,cj⟩ := P.split hi hj dist
  obtain ⟨B,hB,nB,bi,bj⟩ := P.pick_two i j
  obtain ⟨u,hu,hu'⟩ := Conductor.dual (P.R.nonzero i) move
  obtain ⟨w,e⟩ := P.represent hi hj dist hB nB bi bj
    (combine_mem P.R.generic.1 P.R.nonzero hC (subset_univ _) u)
    ((combine_eval P.R.nonzero hC u i ci).mpr hu)
    ((Near.eval_zero d v P.R.nonzero hC u j).mpr fun h => (cj h).elim)
  obtain ⟨s,hs,cs⟩ := P.word hC u z
  obtain ⟨t,ht,bt⟩ := P.word hB w z
  have sz (k) (hk : k ∉ support d C) : s k = 0 := by_contra fun n => hk ((cs k).mp n).1
  have tz (k) (hk : k ∉ support d B) : t k = 0 := by_contra fun n => hk ((bt k).mp n).1
  refine ⟨s-t,?_,?_,?_,?_⟩
  · rw [LinearMap.mem_ker,map_sub,hs,ht,e,sub_self]
  · rw [Pi.sub_apply,tz i bi,sub_zero]
    exact (cs i).mpr ⟨ci,by simp [hu']⟩
  · rw [Pi.sub_apply,sz j cj,tz j bj,sub_self]
  intro k h
  by_contra hk
  exact h (by rw [Pi.sub_apply,sz k (fun H => hk (P.full _ hC H)),
    tz k (fun H => hk (P.full _ hB H)),sub_self])

lemma fixed (hi : i ∈ P.G) (z : Vec 3 ℂ) : point d z i ∈ ℂ ∙ point d v i := by
  by_contra move
  obtain ⟨j,hj,dist⟩ : ∃ j ∈ P.G, point d v j ∉ ℂ ∙ point d v i := by
    by_contra! h
    obtain ⟨u,hu,ui,_⟩ := common_kernel (Placement.row (point d v i)) (Placement.row (point d v i))
    have ha : P.A ≠ 0 := by
      obtain ⟨k,hk⟩ := (mem_support d P.A i).mp hi
      intro e
      simp [e,gamma] at hk
    apply P.np _ P.ha ha
    refine ⟨u,hu,?_⟩
    intro j hj
    obtain ⟨x,hx⟩ := Submodule.mem_span_singleton.mp (h j hj)
    rw [← hx,dotProduct_smul,dotProduct_comm u,show point d v i ⬝ᵥ u = 0 from ui,smul_zero]
  obtain ⟨t,kt,ti,_,supp⟩ := P.relation hi hj dist move
  obtain ⟨f,hf⟩ := finrank_le_one_iff.mp (one P.R P.five)
  obtain ⟨a,ha⟩ := hf ⟨t,kt⟩
  have et : a • f.val = t := congrArg Subtype.val ha
  apply ti
  suffices t = 0 by rw [this]; rfl
  apply moving_independent P.R move kt
  intro k hk
  by_contra nk
  obtain ⟨s,ks,si,sk,_⟩ := P.relation hi (supp k hk) nk move
  obtain ⟨b,hb⟩ := hf ⟨s,ks⟩
  have es : b • f.val = s := congrArg Subtype.val hb
  rw [← es,Pi.smul_apply,smul_eq_mul] at si sk
  rw [← et,Pi.smul_apply,smul_eq_mul,(mul_eq_zero.mp sk).resolve_left (mul_ne_zero_iff.mp si).1,
    mul_zero] at hk
  exact hk rfl

end Stage

theorem fifteen (R : Ready d v) (np : Narrow.Nonplanar d v)
    (three : Module.finrank ℂ (D d v) = 3) (five : Module.finrank ℂ (E d v) = 5) :
    ∃ I : Finset (Fin 21), 15 ≤ I.card ∧ ∀ i ∈ I, (U d i).rank ≤ 1 := by
  obtain ⟨C,hc,h⟩ := full_word d v
  let P : Stage d v := ⟨R,np,three,five,C,hc,h⟩
  exact ⟨P.G,P.many,fun i hi => low_of_fixed R i (P.fixed hi)⟩

end
end MatrixAlgebras.R017773.ThreeActive

