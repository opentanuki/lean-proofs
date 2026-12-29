import MatrixAlgebras.R017773.MovingInverse
import MatrixAlgebras.R017773.CubicResidual
import MatrixAlgebras.R017773.ThreeGrowthDominant
import MatrixAlgebras.R017773.FixedBound
namespace MatrixAlgebras.R017773.Moving
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Col} {i j : Idx}

variable (F : CubicCode.Pair d v) (good : Good d v)

include good in
lemma common (le : Module.finrank ℂ (residual d v) ≤ 1) (ne : F.moving.Nonempty) :
    ∃ k : Col, k ≠ 0 ∧ ∀ i ∈ F.moving, point d k i = 0 := by
  rcases F.moving_split le good.avoid with h|inv
  · exact h
  have sub : F.moving ⊆ F.G := fun i hi => ((F.mem_moving i).mp hi).1
  have small : (F.G \ F.moving).card ≤ 6 := by
    apply le_trans _ (F.still_six le inv good.out ne)
    apply card_le_card
    intro i hi
    obtain ⟨g,h⟩ := mem_sdiff.mp hi
    exact (F.mem_still i).mpr ⟨g,by_contra fun e => h ((F.mem_moving i).mpr ⟨g,e⟩)⟩
  have dim := TwoImage.twelve F F.moving sub small inv (pencil F le inv good ne)
  have := F.thirteen ne
  omega

lemma motion (Q : OneWord.Factor d v) : F.moving.Nonempty := by
  by_contra no
  let P : FixedCase.Setup d v :=
    ⟨F,Q,F.fixed_of_empty no,TwoImage.unique F.R F.hd F.non Q,ThreeGrowth.fewer d Narrow.every⟩
  obtain ⟨k,hk,plane⟩ := P.dominant
  obtain ⟨R⟩ := FixedCase.frame P k hk plane
  exact R.impossible

structure Shared (d : SquareAlgorithm ℂ 21) (v : Col) where
  F : CubicCode.Pair d v
  good : Good d v
  hz : Module.finrank ℂ (Z d v) = 1
  le : Module.finrank ℂ (residual d v) ≤ 1
  ne : F.moving.Nonempty
  k : Col
  nk : k ≠ 0
  kill : ∀ i ∈ F.moving, point d k i = 0



include good in
lemma shared (hd : Module.finrank ℂ (D d v) = 2) (he : Module.finrank ℂ (E d v) = 4)
    (hz : Module.finrank ℂ (Z d v) = 1) (non : Narrow.Nonplanar d v) :
    ∃ P : Shared d v, Nonempty (OneWord.Factor d v) ∨ 17 ≤ P.F.G.card := by
  rcases TwoImage.classify good.ready hd hz non with q | ⟨C,hc,nc,s,ns,h⟩
  · obtain ⟨Q⟩ := q
    obtain ⟨B,hb,nb,_⟩ := Near.pick d v good.ready.nonzero ∅ (by rw [hd]; simp)
    obtain ⟨X,_⟩ := CubicCode.obtain_pair good.ready hd he non hb nb
    have e := motion X Q
    have l := X.factored_bound Q
    obtain ⟨k,nk,kill⟩ := common X good l e
    exact ⟨⟨X,good,hz,l,e,k,nk,kill⟩,Or.inl ⟨Q⟩⟩
  obtain ⟨X,ex⟩ := CubicCode.obtain_pair good.ready hd he non hc nc
  rw [← ex] at h
  obtain ⟨e,n⟩ := X.seventeen s ns h (ThreeGrowth.fewer d Narrow.every)
  have l := X.singular_bound s ns h hz
  obtain ⟨k,nk,kill⟩ := common X good l e
  exact ⟨⟨X,good,hz,l,e,k,nk,kill⟩,Or.inr n⟩

end
end MatrixAlgebras.R017773.Moving

