import MatrixAlgebras.R017773.MovingBound
import MatrixAlgebras.R017773.ActiveGeneric
import MatrixAlgebras.R017773.TwoFour
namespace MatrixAlgebras.R017773.Moving
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Col} {i j : Idx}

open CubicCode.Pair Filter Topology

lemma choices : Flags.Plenty (fun d v => Good d v ∧ Custom d v) := by
  intro d O op ne
  obtain ⟨W,ow,nw,sub,h⟩ := custom_often d O op ne
  obtain ⟨v,hv,hw⟩ := plenty d W ow nw
  refine ⟨v,sub hv,?_⟩
  filter_upwards [hw,ow.mem_nhds hv] with w r mem
  exact ⟨r,h w mem⟩

/-- The remaining obstruction has four fixed parameter values, a
nonempty moving set with common kernel and a factored second conductor. -/
theorem last_case (d : SquareAlgorithm ℂ 21) :
    ∃ a : SquareAlgorithm ℂ 21, ∃ v, ∃ P : Shared a v, Custom a v ∧
      Nonempty (OneWord.Factor a v) ∧ (P.F.still.image P.F.param).card = 4 := by
  obtain ⟨a,x,⟨g,c⟩,lt⟩ := Flags.below_three_in d choices (fun _ _ h => h.1.ready)
  obtain ⟨pat,np⟩ := (Narrow.every a).2.2.2 x g.ready
  have h : Module.finrank ℂ (D a x) = 2 ∧ Module.finrank ℂ (E a x) = 4 ∧
      Module.finrank ℂ (Z a x) = 1 := by
    have := ThreeGrowth.no_three a x g.ready
    unfold Narrow.Pattern at pat
    omega
  obtain ⟨P,r⟩ := shared g h.1 h.2.1 h.2.2 np
  obtain ⟨four,size⟩ := TwoImage.four P.F P.nk P.ne P.kill (Narrow.every a).1
  exact ⟨a,x,P,c,r.resolve_right (by omega),four⟩

end
end MatrixAlgebras.R017773.Moving

