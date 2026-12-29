import MatrixAlgebras.R017773.AtomCover

/-! At least two original labels detect the remaining direction.
A zero evaluation at such a label propagates to its full target atom. -/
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

lemma Cover.second (C : Cover A P a) (k : X) :
    ∃ j : X, j ≠ k ∧ A.u j ⬝ᵥ a ≠ 0 := by
  by_contra! h
  have span : a ∈ K ∙ A.z k := by
    refine Submodule.mem_span_singleton.mpr ⟨A.u k ⬝ᵥ a,?_⟩
    by_contra ne
    obtain ⟨j,hj⟩ := A.detect _ (sub_ne_zero.mpr ne)
    change A.u j ⬝ᵥ ((A.u k ⬝ᵥ a) • A.z k - a) ≠ 0 at hj
    have eq : A.u j ⬝ᵥ A.z k = if j = k then 1 else 0 := A.dual j k
    rw [dotProduct_sub,dotProduct_smul,eq] at hj
    by_cases e : j = k
    · subst j; simp at hj
    simp [e,h j e] at hj
  obtain ⟨F,hF,hk⟩ := C.each k
  obtain ⟨b,hb,ne,eq⟩ := C.used F hF
  obtain ⟨M,hm,⟨L⟩⟩ := Frame.c_data hF
  obtain ⟨c,_,hc⟩ := link_direction A L hm k hk
  obtain ⟨i,hi⟩ := cell_live P hb
  have mem := (mem_sdiff.mp (eq ▸ hi : i ∈ F \ X)).1
  obtain ⟨j,_,rfl,rfl⟩ := (cell_iff P _ _).mp hi
  apply ray_diff C.ha hb ne.symm
  rw [direction]
  apply Submodule.smul_mem
  obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp (Shortening.full_line L hm _ mem P.v)
  rw [show point d P.v j.val = _ from hl.symm,hc]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Extras.reverse_line (ray_ne C.ha) span))

lemma spread (hs : IsSupport d B X) {k : X} {F : Support 21}
    (hF : F ∈ parts d 2) (hk : k.val ∈ F) {w : Vec 3 K}
    (zero : (A.y ᵥ* V d k.val) ⬝ᵥ w = 0) : ∀ i ∈ F, V d i *ᵥ w = 0 := by
  obtain ⟨M,_,⟨L⟩⟩ := Frame.c_data hF
  have hv (i) (hi : i ∈ F) : V d i = vecMulVec (L.z ⟨i,hi⟩) L.y := L.first ⟨i,hi⟩
  have hn := (hs k.val).mp k.property
  rw [A.test,Frame.eval_row,hv _ hk,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul] at hn
  rw [hv _ hk,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul] at zero
  have hw := (mul_eq_zero.mp zero).resolve_left (left_ne_zero_of_mul hn)
  intro i hi
  rw [hv _ hi,Frame.outer_mulVec,hw,zero_smul]

lemma apart (hx : X ∈ parts d 1) {k j : X} (ne : j ≠ k)
    {F G : Support 21} (hF : F ∈ parts d 2) (hk : k.val ∈ F)
    (hG : G ∈ parts d 2) (hj : j.val ∈ G) : Disjoint F G := by
  apply disjoint_left.mpr
  intro i hi hi'
  have eq := parts_separate d _ _ hF _ hG ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩
  apply ne
  exact Subtype.ext (card_le_one.mp (parts_thin d 1 2 (by decide) _ hx _ hG)
    j.val (mem_inter.mpr ⟨j.property,hj⟩) k.val (mem_inter.mpr ⟨k.property,eq ▸ hk⟩))

lemma Cover.active (C : Cover A P a) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (nt : t ≠ 0) {z : Vec 3 K} (hz : A.y ⬝ᵥ z = 1) :
    ∃ k : X, A.u k ⬝ᵥ a ≠ 0 ∧ ∃ w, residual A P a t k z (pure P w) ≠ 0 := by
  by_contra! h
  have killed (j : X) (hj : A.u j ⬝ᵥ a ≠ 0) (w) (hw : t ⬝ᵥ w = 0) :
      (A.y ᵥ* V d j.val) ⬝ᵥ w = 0 := by
    have eq (u) := h j hj u
    have nz : gamma d j.val (vecMulVec a t) ≠ 0 := by
      intro zero
      obtain ⟨v,hv⟩ := RayDimension.unit nt
      have he := eq v
      change (A.u j ⬝ᵥ a) * (t ⬝ᵥ (vecMulVec v A.y *ᵥ z)) -
        gamma d j.val (vecMulVec a t) * beta d (vecMulVec v A.y) j.val = 0 at he
      rw [zero,zero_mul,sub_zero,Frame.outer_mulVec,hz,one_smul,hv,mul_one] at he
      exact hj he
    have he := eq w
    change (A.u j ⬝ᵥ a) * (t ⬝ᵥ (vecMulVec w A.y *ᵥ z)) -
      gamma d j.val (vecMulVec a t) * beta d (vecMulVec w A.y) j.val = 0 at he
    rw [Frame.outer_mulVec,hz,one_smul,hw,mul_zero,zero_sub,neg_eq_zero,Frame.eval_row] at he
    exact (mul_eq_zero.mp he).resolve_left nz
  obtain ⟨k,hk⟩ := A.detect a (ray_ne C.ha)
  obtain ⟨j,ne,hj⟩ := C.second A k
  obtain ⟨F,hF,kF⟩ := C.each k
  obtain ⟨G,hG,jG⟩ := C.each j
  have le := Line.capacity d le_rfl t nt (F ∪ G) (by
    intro i hi w hw
    rcases mem_union.mp hi with hi | hi
    · exact spread A hs hF kF (killed k hk _ hw) i hi
    exact spread A hs hG jG (killed j hj _ hw) i hi)
  rw [card_union_of_disjoint (apart hx ne hF kF hG jG),
    parts_triple d 2 _ hF,parts_triple d 2 _ hG] at le
  omega

end
end MatrixAlgebras.R017773.AtomProjection
