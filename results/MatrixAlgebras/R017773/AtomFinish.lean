import MatrixAlgebras.R017773.AtomPairs

/-! The remaining direction and two full atoms would yield nine
labels annihilated by the same nonzero vector, contradicting the
plane bound. This removes the second conductor hypothesis. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
open MatrixAlgebras.R017773.AtomGraph
variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable {P Q : Setup d A.y} {a t : Vec 3 K}

lemma plane {w : Vec 3 K} (nw : w ≠ 0) (I : Support 21)
    (kill : ∀ i ∈ I, V d i *ᵥ w = 0) : I.card ≤ 8 := by
  refine (card_le_card ?_).trans (Sections.eight le_rfl (cycle (Few.flip d)) w nw)
  intro i hi
  apply Frame.mem_labels.mpr
  intro z
  have eq : U (cycle (Few.flip d)) i = (V d i)ᵀ := by
    rw [cycle_U]
    ext a b
    simp [V,Few.flip,Tensor.rowMajorTranspose]
  rw [eq,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,kill i hi,dotProduct_zero]

theorem exclude (H : Weak P Q) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (clean : Clean P) : False := by
  obtain ⟨a,C⟩ := covering A H hx hs clean
  obtain ⟨t,nt,ht,seen⟩ := row_of_closed P (H.closed P Q) C.ha
  obtain ⟨z,hz⟩ := RayDimension.unit A.y_ne
  obtain ⟨k,_,v,diff⟩ := C.active A hx hs nt hz
  have tx := C.nonzero A H hx hs clean nt ht seen hz diff
  obtain ⟨j,ne,hj⟩ := C.second A k
  obtain ⟨F,hF,kF⟩ := C.each k
  obtain ⟨G,hG,jG⟩ := C.each j
  obtain ⟨w,nw,tw,kw⟩ := common_kernel (row t) (row (A.y ᵥ* V d k.val))
  have F0 := spread A hs hF kF kw
  have G0 : ∀ i ∈ G, V d i *ᵥ w = 0 := by
    have h : pure P w ∈ (code P a).ker :=
      paired A H hx C.ha nt seen hz diff tw P.sv (.inr (F0 _ kF))
    have eq := residual_eq A j hz seen hx h
    change (A.u j ⬝ᵥ a) * (t ⬝ᵥ (vecMulVec w A.y *ᵥ z)) -
      gamma d j.val (vecMulVec a t) * beta d (vecMulVec w A.y) j.val = 0 at eq
    change t ⬝ᵥ w = 0 at tw
    rw [Frame.outer_mulVec,hz,one_smul,tw,mul_zero,zero_sub,neg_eq_zero,Frame.eval_row] at eq
    have nz : gamma d j.val (vecMulVec a t) ≠ 0 :=
      right_ne_zero_of_mul ((scaled_gamma d (A.last j) a t).symm ▸ mul_ne_zero hj tx)
    exact spread A hs hG jG ((mul_eq_zero.mp eq).resolve_left nz)
  have bound := plane (d:=d) nw (F ∪ G ∪ cell P a) (by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (mem_union.mp h).elim (F0 _) (G0 _)
    apply restore A H hx hs clean C.ha nt ht seen {k.val} _ i h w tw
    · simpa using F0 _ kF
    intro w' tw' kw' f hf
    exact paired A H hx C.ha nt seen hz diff tw' hf (.inr (kw' _ (mem_singleton_self _))))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨C.disj A hx hF,C.disj A hx hG⟩),
    card_union_of_disjoint (apart hx ne hF kF hG jG),
    parts_triple d 2 _ hF,parts_triple d 2 _ hG] at bound
  have size := C.size A hx nt ht
  omega

variable [CompleteSpace K] [CharZero K] [IsAlgClosed K]

theorem attain (hx : X ∈ parts d 1) (hs : IsSupport d B X) (hp : Rich A P) :
    ∃ R : Setup d A.y, Rich A R ∧ Module.finrank K R.Z ≤ 1 := by
  obtain ⟨Q,_,hn⟩ := second_sample A P hp
  obtain ⟨R,hr,gen,ne,st,clean⟩ := exists_stable A P Q hp hn
  refine ⟨R,hr,?_⟩
  by_contra! high
  obtain ⟨H⟩ := weak A R Q hx hs hr gen st ne high
  exact exclude A H hx hs clean

def Local (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    ∃ P : Setup d A.y, Rich A P

def All (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Local (atPart d a) ∧ Local (Few.flip (atPart d a))

theorem sample (h : Local d) : RayDimension.Sample d := by
  intro X B hx hs A
  obtain ⟨P,hp⟩ := h hx hs A
  obtain ⟨R,hr,low⟩ := attain A hx hs hp
  exact ⟨R,hr,Or.inr low⟩

theorem samples (h : All d) : RayDimension.Samples d :=
  fun a => ⟨sample (h a).1,sample (h a).2⟩

end
end MatrixAlgebras.R017773.AtomProjection
