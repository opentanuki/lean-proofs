import MatrixAlgebras.R017773.ClassPair

/-! Excluding fourteen active labels. The pair must be in both planes.
The escaping output vector belongs to both corresponding five-class
planes and hence is proportional to the original atom column. But then
the remaining stationary tests force too many disjoint full atoms. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x : Vec 3 K}
variable {P Q : Setup d A.y} {T : Two P Q} {c : Vec 3 K}

lemma Link.exclude (H : Link T) (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (sep : Separated P) (hn : Q.v ∉ K ∙ P.v) (full : Full P)
    (ind : LinearIndependent K (fun i : rest P => W d i.val))
    (hc : c ∈ rays P) (size : (cell P c).card = 2)
    (many : 5 ≤ (rays P).card) (total : (live P).card ≤ 14)
    (lc : T.l ⬝ᵥ c = 0) : False := by
  have left := paired_five A P Q hs hx sep hn full ind T hc size lc
  have rc := H.intersection A hs hx sep full ind hc size lc left
  have right := paired_five A P Q hs hx sep hn full ind T.flip hc size rc
  obtain ⟨a,b,h⟩ := H.in_plane A hs hx sep left
  obtain ⟨u,v,h'⟩ := H.flip.in_plane A hs hx sep right
  change H.w = u • A.x + v • T.right.v at h'
  apply H.off_line A hs hx sep full ind hc size lc rc many total
  have zero : P.rows A.x = 0 := by
    funext i
    rw [P.row_apply,← A.test]
    have hi : i.val ∉ X := mem_compl.mp ((complement A P hx) ▸ i.property : i.val ∈ Xᶜ)
    exact not_ne_iff.mp (mt (hs _).mpr hi)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp T.left.nz
  have he := congrFun (congrArg P.rows (h.symm.trans h')) i
  simp only [map_add,map_smul,zero,smul_zero,zero_add,Pi.smul_apply,smul_eq_mul,
    T.disjoint i hi,mul_zero] at he
  rw [(mul_eq_zero.mp he).resolve_right hi,zero_smul,add_zero] at h
  exact Submodule.mem_span_singleton.mpr ⟨a,h.symm⟩

variable [CompleteSpace K] [CharZero K] (P : Setup d A.y)

theorem thirteen_labels (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (full : Full P) : (live P).card ≤ 13 := by
  by_contra! big
  obtain ⟨Q,hq,hn⟩ := second_sample A P hp
  obtain ⟨L⟩ := fork A P Q hx hs hp hq hn full big
  obtain ⟨T,⟨H⟩⟩ := L.link hn
  have ind := tight A P Q hx hs hp hq hn full big
  have many := five_directions A P hx hs hp full
  have total := fourteen A P Q hx hs hp hq hn full
  obtain ⟨c,hc,size⟩ := pair_cell A P hx full many total
  rcases T.zero c hc with left | right
  · exact H.exclude A hs hx hp.2 hn full ind hc size many total left
  exact H.flip.exclude A hs hx hp.2 hn full ind hc size many total right

def Sample (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    ∃ P : Setup d A.y, Rich A P ∧
      (5 ≤ Module.finrank K (D d P.v) ∨ Module.finrank K P.Z ≤ 1)

def Samples (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Sample (atPart d a) ∧ Sample (Few.flip (atPart d a))

theorem of_sample (h : Sample d) : Atoms d := by
  intro X B hx hs A
  obtain ⟨P,hp,dim⟩ := h hx hs A
  have hj : P.J.card = 18 := by
    rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple d 1 _ hx]
  have full : Full P := dim.elim (fun hd => ⟨hj,hp.1,hd⟩) (full_of_one P hj hp.1)
  exact ⟨P,hp,dim,Or.inr (thirteen_labels A P hx hs hp full)⟩

theorem of_samples (h : Samples d) : Every d := fun a =>
  ⟨of_sample (h a).1,of_sample (h a).2⟩

end
end MatrixAlgebras.R017773.RayDimension
