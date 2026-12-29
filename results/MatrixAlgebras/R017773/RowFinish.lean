import MatrixAlgebras.R017773.RowWeight

/-! Every oriented atom admits a projection of product rank at least
four with no nonzero row supported on one direction. -/
namespace MatrixAlgebras.R017773.RowRank
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
open MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.RectCut
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
variable {x t : Vec 3 K}

lemma no_line (gen : General d s x) (r : mask d s x t ∈ Rel d s)
    (sep : Separated P) (nz : P.rows t ≠ 0) (low : Low d s)
    (size : P.J.card = 18) (rank : Module.finrank K P.Y = 2)
    (big : 4 ≤ (blockSet d s t).card) : False := by
  obtain ⟨a,na,gone⟩ := fixed P gen sep nz low size big
  have sub : blockSet d s t ⊆ P.J := fun i hi => active P i ((block_iff _ _).mp hi).1
  have le := RectCut.four P (Rect.eleven K) sep size rank na sub gone
  obtain ⟨I,hi,sz,e,he⟩ := choose_rows P sep na gone
  obtain ⟨M⟩ := erase_rows P (hi.trans sdiff_subset) e he
  have count : (P.J \ I).card = 16 := by
    rw [card_sdiff_of_subset (hi.trans sdiff_subset),size,sz,rank]
  have inside : blockSet d s t ⊆ P.J \ I := by
    intro i h
    exact mem_sdiff.mpr ⟨sub h,fun hit => (mem_sdiff.mp (hi hit)).2 h⟩
  refine no_block P M na count inside (le_antisymm le big) gone r ?_
  intro i
  constructor
  · intro hi
    rw [mask,ite_eq_left hi]
    exact gen i ((block_iff _ _).mp hi).1
  intro h
  by_contra hi
  exact h (ite_eq_right hi)

variable [CompleteSpace K] {X : Support 21} {B : Mat K} (A : AtomData d B X)

theorem rich (hx : X ∈ parts d 1) (hs : IsSupport d B X) :
    ∃ P : Setup d A.y, Rich A P := by
  by_contra none
  have low : Low d A.y := fun P sep =>
    by_contra fun h => none ⟨P,by omega,sep⟩
  obtain ⟨x,gen⟩ := general d A.y
  obtain ⟨P,sep⟩ := exists_sep A hx hs
  have split : ∀ t, mask d A.y x t ∈ Rel d A.y := by
    by_cases seven : (Line.off d A.y).card ≤ 7
    · obtain ⟨Q,sq,hq⟩ := exists_span A hx hs seven ⟨P,sep⟩
      exact relation Q gen hq sq low
    exact eight P (by have := off_size le_rfl d A.y_ne; omega) x
  obtain ⟨t,nz,big⟩ := biggest A P hx hs gen split
  have size : P.J.card = 18 := by
    rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple d _ _ hx]
  exact no_line P gen (split t) sep nz low size (row_rank A P hx hs) big

theorem all (d : SquareAlgorithm K 21) : AtomProjection.All d := by
  intro a
  exact ⟨fun hx hs A => rich A hx hs,fun hx hs A => rich A hx hs⟩

end
end MatrixAlgebras.R017773.RowRank
