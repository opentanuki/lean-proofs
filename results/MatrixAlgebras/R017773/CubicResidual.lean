import MatrixAlgebras.R017773.CubicGate
import MatrixAlgebras.R017773.CubicAnother
import MatrixAlgebras.R017773.FixedCase

/-! The two-dimensional conductor leaves at most one dimension of
relations on the lifted family, in both second-conductor cases. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

include F in
lemma factored_bound (Q : OneWord.Factor d v) : Module.finrank ℂ (residual d v) ≤ 1 := by
  have h := Exterior.physical_bound Q F.R.generic.1 F.R.good F.R.outside
  rw [F.he] at h
  have := residual_le (d := d) (v := v)
  omega

include F in
lemma thirteen (move : F.moving.Nonempty) : 13 ≤ Module.finrank ℂ (lifted d v) := by
  obtain ⟨i,hi⟩ := move
  obtain ⟨a,b,h⟩ := F.moves hi
  have hn : Module.finrank ℂ (residual d v) ≠ 0 := by
    intro e
    have he := F.in_kernel a b
    rw [Submodule.finrank_eq_zero.mp e,Submodule.mem_bot] at he
    exact h (congrFun he i)
  have := F.lower
  omega

variable (s : Vec 3 ℂ) (ns : s ≠ 0)
variable (h : ∀ u, ∃ x, combine (C:=F.B) u = vecMulVec x s)

include ns h in
lemma singular_bound (hz : Module.finrank ℂ (Z d v) = 1) :
    Module.finrank ℂ (residual d v) ≤ 1 := by
  have none : noAtom d := fun y => Reduction.no_atoms d ⟨2,y⟩
  have n := F.twenty hz
  have le := TwoImage.fourteen F s ns h n
    (fun y => Reduction.no_atoms d ⟨1,y⟩) (F.group_ranks none)
  have left := F.first_le
  have base := F.lower
  by_contra! bad
  obtain ⟨P⟩ := F.pivots
  have z := P.count s ns h (by omega) none
  unfold TwoImage.code at z
  omega

include ns h in
lemma seventeen (few : FixedCase.Few d) : F.moving.Nonempty ∧ 17 ≤ F.G.card := by
  have le := TwoImage.count F s ns h
  have lower := F.lower
  have upper := F.first_le
  have move : F.moving.Nonempty := by
    by_contra no
    have e := few F.G (by
      intro i hi
      apply ThreeActive.low_of_fixed F.R
      by_contra m
      exact no ⟨i,(F.mem_moving i).mpr ⟨hi,m⟩⟩)
    omega
  have := F.thirteen move
  exact ⟨move,by omega⟩

lemma fixed_of_empty (no : ¬ F.moving.Nonempty) : ∀ i ∈ F.G, Fixed d v i := by
  intro i hi
  by_contra m
  exact no ⟨i,(F.mem_moving i).mpr ⟨hi,m⟩⟩

end Pair

end
end MatrixAlgebras.R017773.CubicCode

