import MatrixAlgebras.R017773.ActiveRead
import MatrixAlgebras.R017773.ActiveSmall
import MatrixAlgebras.R017773.ActiveSplit
import MatrixAlgebras.R017773.TwoFour

/-! Exclusion of a common kernel on all moving matrices in the
factored case. The test ratios are constant on the finite choices
of fixed clusters, contradicting genericity at the moving probes. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

theorem no_kernel (Q : OneWord.Factor d v) (custom : Custom d v) (move : F.moving.Nonempty)
    {k : Vec 3 ℂ} (nk : k ≠ 0) (kill : ∀ i ∈ F.moving, point d k i = 0) : False := by
  have none : noAtom d := fun y => Reduction.no_atoms d ⟨2,y⟩
  obtain ⟨four,_⟩ := TwoImage.four F nk move kill none
  have m := TwoImage.moving_eight F nk kill
  obtain ⟨nv,van⟩ := vector_ne nk kill
  have rows (i) (hi : i ∈ F.still) : ∃ s ∈ RowSpace d (F.cluster i) F.moving (vector d F.moving),
      s ≠ 0 ∧ GoodRow F i s ∧ s ᵥ* Q.A ∈ ℂ ∙ point d v i := by
    obtain ⟨_,_,active,_⟩ := F.interp_shape four hi
    obtain ⟨s,hs,ns,good,line,_⟩ := F.row_split Q nv van hi active
    exact ⟨s,hs,ns,good,line⟩
  obtain ⟨S,sub,sz,inj⟩ := F.representatives four
  refine F.contradiction sub sz inj ?_ custom move
  intro i hi
  obtain ⟨_,_,active,all⟩ := F.interp_shape four (sub hi)
  obtain ⟨s,hs,ns,_,_,eq⟩ := F.row_split Q nv van (sub hi) active
  exact F.normalize (sub hi) active all hs ns eq
    (F.rows_small Q (F.factored_bound Q) move m nv van rows i (sub hi))

end Pair

end
end MatrixAlgebras.R017773.CubicCode

