import MatrixAlgebras.R017773.ClassTriple
import MatrixAlgebras.R017773.RectLine
import MatrixAlgebras.R017773.Rect
import MatrixAlgebras.R017773.RayLocal

/-! The remaining sufficient conditions involve one projection and
the code of projected rows at each oriented atom. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
variable {d : SquareAlgorithm K 21} {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y)

omit [CompleteSpace K] in
theorem five_directions (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (full : Full P) : 5 ≤ (rays P).card :=
  directions A P hx hs full (capacity A P hx full
    (RectCut.capacity A P (Rect.eleven K) hx hs hp.2))

theorem small (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (full : Full P) (large : Seven A P) : (live P).card ≤ 13 := by
  by_contra! big
  obtain ⟨Q,hq,hn⟩ := second_sample A P hp
  obtain ⟨L⟩ := fork A P Q hx hs hp hq hn full big
  obtain ⟨T⟩ := L.two hn
  have hi := tight A P Q hx hs hp hq hn full big
  obtain ⟨a,ha,sz⟩ := pair_cell A P hx full (five_directions A P hx hs hp full)
    (fourteen A P Q hx hs hp hq hn full)
  rcases T.zero a ha with left | right
  · have bound := nine P Q T.l hn T.nl full T.right ((by decide : 6 ≤ 7).trans
      (large _ T.right.nz))
    exact impossible_class A P Q hx hs full hp.2 hi T.left (large _ T.left.nz) bound ha sz left
  have bound := nine P Q T.r hn T.nr full T.left ((by decide : 6 ≤ 7).trans
    (large _ T.left.nz))
  exact impossible_class A P Q hx hs full hp.2 hi T.right (large _ T.right.nz) bound ha sz right

structure Input : Prop where
  rich : Rich A P
  dimension : 5 ≤ Module.finrank K (D d P.v) ∨ Module.finrank K P.Z ≤ 1
  rows : Seven A P ∨ (live P).card ≤ 13

def One (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    ∃ P : Setup d A.y, Input A P

def All (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, One (atPart d a) ∧ One (Few.flip (atPart d a))

lemma of_one (h : One d) : Oriented d := by
  intro X B hx hs A
  obtain ⟨P,hp⟩ := h hx hs A
  have hj : P.J.card = 18 := by
    rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple d 1 _ hx]
  have full : Full P := hp.dimension.elim (fun hd => ⟨hj,hp.rich.1,hd⟩)
    (full_of_one P hj hp.rich.1)
  exact ⟨P,hp.rich,hp.dimension,Or.inl (five_directions A P hx hs hp.rich full),
    Or.inl (hp.rows.elim (small A P hx hs hp.rich full) id)⟩

theorem of_all (h : All d) : Data d := fun a =>
  ⟨of_one (h a).1,of_one (h a).2⟩

end
end MatrixAlgebras.R017773.RayDimension
