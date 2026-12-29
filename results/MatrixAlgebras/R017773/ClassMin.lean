import MatrixAlgebras.R017773.ClassFive
import MatrixAlgebras.R017773.ClassLocal

/-! A five-label row is the only remaining exception to the
thirteen-label bound under the rank and separation conditions. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
variable {d : SquareAlgorithm K 21} {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y)

def NoFive : Prop := ∀ x, (classLabels P x).card ≠ 5

theorem small_of_no_five (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (full : Full P) (h : NoFive A P) : (live P).card ≤ 13 := by
  by_contra! big
  obtain ⟨Q,hq,hn⟩ := second_sample A P hp
  obtain ⟨L⟩ := fork A P Q hx hs hp hq hn full big
  obtain ⟨T⟩ := L.two hn
  have hi := tight A P Q hx hs hp hq hn full big
  have six (x) (nz : P.rows x ≠ 0) : 6 ≤ (classLabels P x).card := by
    have lb := lower_five x A P hs hx hp.2 nz
    have ne := h x
    omega
  obtain ⟨a,ha,sz⟩ := pair_cell A P hx full (five_directions A P hx hs hp full)
    (fourteen A P Q hx hs hp hq hn full)
  rcases T.zero a ha with left | right
  · have bound := nine P Q T.l hn T.nl full T.right (six _ T.right.nz)
    have large := not_six A P Q hx hs hn full hp.2 T (six _ T.left.nz)
    exact impossible_class A P Q hx hs full hp.2 hi T.left large bound ha sz left
  have bound := nine P Q T.r hn T.nr full T.left (six _ T.left.nz)
  have large := not_six A P Q hx hs hn full hp.2 T.flip (six _ T.right.nz)
  exact impossible_class A P Q hx hs full hp.2 hi T.right large bound ha sz right

structure Conditions : Prop where
  rich : Rich A P
  dimension : 5 ≤ Module.finrank K (D d P.v) ∨ Module.finrank K P.Z ≤ 1
  rows : NoFive A P ∨ (live P).card ≤ 13

def Atoms (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    ∃ P : Setup d A.y, Conditions A P

def Every (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Atoms (atPart d a) ∧ Atoms (Few.flip (atPart d a))

lemma of_atoms (h : Atoms d) : One d := by
  intro X B hx hs A
  obtain ⟨P,hp⟩ := h hx hs A
  have hj : P.J.card = 18 := by
    rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple d 1 _ hx]
  have full : Full P := hp.dimension.elim (fun hd => ⟨hj,hp.rich.1,hd⟩)
    (full_of_one P hj hp.rich.1)
  exact ⟨P,hp.rich,hp.dimension,Or.inr
    (hp.rows.elim (small_of_no_five A P hx hs hp.rich full) id)⟩

theorem of_every (h : Every d) : All d := fun a =>
  ⟨of_atoms (h a).1,of_atoms (h a).2⟩

end
end MatrixAlgebras.R017773.RayDimension
