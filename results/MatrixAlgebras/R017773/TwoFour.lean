import MatrixAlgebras.R017773.TwoInterp
import MatrixAlgebras.R017773.TwoConic

/-! Four fixed levels and at most sixteen active labels in the
common-kernel motion case. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}

open MatrixAlgebras.R017773.CubicCode MatrixAlgebras.R017773.Lifting
variable [IsAlgClosed K] (F : Pair d v) (I : Support 21)
open Classical

omit [IsAlgClosed K] in
lemma moving_eight (nk : k ≠ 0) (kill : ∀ i ∈ F.moving, point d k i = 0) :
    F.moving.card ≤ 8 := by
  refine (card_le_card ?_).trans (Sections.eight le_rfl (Few.flip (cycle d)) k nk)
  intro i hi
  apply Frame.mem_labels.mpr
  intro z
  rw [show U (Few.flip (cycle d)) i = (W (cycle d) i)ᵀ from rfl,
    cycle_W,dotProduct_mulVec,vecMul_transpose,
    show U d i *ᵥ k = 0 from kill i hi,zero_dotProduct]

lemma two_per_level (none : noAtom d) (t : K) (ht : t ∈ F.still.image F.param) :
    (F.still.filter (fun i => F.param i = t)).card ≤ 2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  apply CubicCode.Pair.two_fixed none _ (F.R.nonzero i)
  intro j hj z
  obtain ⟨h,he⟩ := mem_filter.mp hj
  obtain ⟨gj,fix⟩ := (F.mem_still j).mp h
  exact Submodule.mem_span_singleton_trans (fix z)
    ((F.parameter_iff ((F.mem_still i).mp hi).1 gj).mp he.symm)

variable [CompleteSpace K] [CharZero K]

lemma still_eight (none : noAtom d) (move : F.moving.Nonempty) : F.still.card ≤ 8 := by
  let J := F.still.image F.param
  let fiber (t : K) := F.still.filter (fun i => F.param i = t)
  have cover : F.still ⊆ J.biUnion fiber := fun i hi => mem_biUnion.mpr
    ⟨F.param i,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum (two_per_level F none)))
  rw [sum_const,smul_eq_mul] at h
  have small : J.card ≤ 4 := le_four F move
  omega

theorem four (nk : k ≠ 0) (move : F.moving.Nonempty)
    (kill : ∀ i ∈ F.moving, point d k i = 0) (none : noAtom d) :
    (F.still.image F.param).card = 4 ∧ F.G.card ≤ 16 := by
  refine ⟨le_antisymm (le_four F move) (four_le F nk kill),?_⟩
  have sub : F.G ⊆ F.moving ∪ F.still := by
    intro i hi
    by_cases fix : CubicCode.Pair.Fixed d v i
    · exact mem_union_right _ ((F.mem_still i).mpr ⟨hi,fix⟩)
    exact mem_union_left _ ((F.mem_moving i).mpr ⟨hi,fix⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (moving_eight F nk kill) (still_eight F none move)))

end
end MatrixAlgebras.R017773.TwoImage

