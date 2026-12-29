import MatrixAlgebras.R017773.FiveCount
import MatrixAlgebras.R017773.ProjectedFamily

/-! When all three labels of the chosen atom are on full target atoms,
the remaining shortened triples already are full atoms. -/
namespace MatrixAlgebras.R017773.ThreePairs
open OpenTanuki Finset Matrix MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.AtomGraph MatrixAlgebras.R017773.FrameMap MatrixAlgebras.R017773.FiveDirections
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {X G F : Support 21} {B : Mat K} {a s : Vec 3 K}
variable (A : AtomData d B X)

lemma missing_coordinate (hs : IsSupport d B X)
    (deg : (neighbors X (parts d 2)).card = 3)
    (T : Slice (d := d) X G a s) (size : G.card = 3) (hit : s ⬝ᵥ A.x ≠ 0) :
    ∃ k : X, A.u k ⬝ᵥ a = 0 := by
  obtain ⟨w,hw⟩ := StationaryRows.triple A T size
  obtain ⟨x,hx,hxs,hxw⟩ := common_kernel (row s) (row w)
  obtain ⟨j,hj⟩ := nonzero_coord A.y_ne
  let z : Vec 3 K := Pi.single j 1
  have hz : A.y ⬝ᵥ z ≠ 0 := by simpa [z] using hj
  obtain ⟨E⟩ := FrameMap.atoms d
  by_contra! bad
  suffices h : (neighbors X (parts d 2)).card ≤ 2 by omega
  apply atMostTwo E hx _ (neighbors_sub _ _)
  intro F hF
  obtain ⟨i,hi⟩ := (mem_neighbors.mp hF).2
  obtain ⟨ix,if'⟩ := mem_inter.mp hi
  let k : X := ⟨i,ix⟩
  have hγ : gamma d i (vecMulVec a s) ≠ 0 := by
    have e := scaled_gamma d (A.last k) a s
    exact right_ne_zero_of_mul (e.symm ▸ mul_ne_zero (bad k) hit)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (projected_difference A T k z hw)
  have h0 := congrArg (fun v : Vec 3 K => v ⬝ᵥ x) ht
  change s ⬝ᵥ x = 0 at hxs
  change w ⬝ᵥ x = 0 at hxw
  simp only [smul_dotProduct,sub_dotProduct,hxs,hxw,mul_zero,zero_sub,eq_neg_iff_add_eq_zero,
    zero_add,smul_eq_mul] at h0
  have h1 : (A.y ᵥ* V d i) ⬝ᵥ x = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hz hγ)
  have hn := (hs i).mp ix
  have hv : V d i = vecMulVec ((E.data F).z ⟨i,if'⟩) (E.row F) :=
    (E.data F).first ⟨i,if'⟩
  rw [A.test,Frame.eval_row,hv,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul] at hn
  rw [hv,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (left_ne_zero_of_mul hn)

lemma in_plane (k : X) (hF : F ∈ neighbors X (parts d 2)) (out : k.val ∉ F) :
    F ⊆ Frame.labels d (A.u k) := by
  obtain ⟨hf,i,hi⟩ := mem_neighbors.mp hF
  obtain ⟨ix,if'⟩ := mem_inter.mp hi
  obtain ⟨C,hc,⟨L⟩⟩ := Frame.c_data hf
  obtain ⟨c,_,he⟩ := link_direction A L hc ⟨i,ix⟩ if'
  have hn : k ≠ (⟨i,ix⟩ : X) := fun eq => out (by rw [eq]; exact if')
  have hz : A.u k ⬝ᵥ A.z ⟨i,ix⟩ = 0 := (A.dual _ _).trans (ite_eq_right hn)
  intro j hj
  apply Frame.mem_labels.mpr
  intro z
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (Shortening.full_line L hc j hj z)
  rw [← hb,he,dotProduct_smul,dotProduct_smul,hz,smul_zero,smul_zero]

include A in
theorem extend_triple (hs : IsSupport d B X) (deg : (neighbors X (parts d 2)).card = 3)
    (T : Slice (d := d) X G a s) (size : G.card = 3)
    (sep : ∀ F ∈ neighbors X (parts d 2), Disjoint F G) :
    G ∈ Extras.used X (parts d 2) := by
  by_contra unused
  obtain ⟨k,hk⟩ := missing_coordinate A hs deg T size (Extras.active_row hs T size unused A)
  let N := neighbors X (parts d 2)
  have one : (N.filter fun F => k.val ∈ F).card ≤ 1 := by
    apply card_le_one.mpr
    intro F hf H hh
    obtain ⟨hf,hi⟩ := mem_filter.mp hf
    obtain ⟨hh,hj⟩ := mem_filter.mp hh
    exact parts_separate d 2 F (mem_neighbors.mp hf).1 H (mem_neighbors.mp hh).1
      ⟨_,mem_inter.mpr ⟨hi,hj⟩⟩
  have two : 1 < (N.filter fun F => k.val ∉ F).card := by
    have he := card_filter_add_card_filter_not (s := N) (fun F => k.val ∈ F)
    change N.card = 3 at deg
    omega
  obtain ⟨F,hf⟩ := card_pos.mp (Nat.zero_lt_of_lt two)
  obtain ⟨H,hh,ne⟩ := exists_mem_ne two F
  obtain ⟨hf,hkf⟩ := mem_filter.mp hf
  obtain ⟨hh,hkh⟩ := mem_filter.mp hh
  have dis : Disjoint H F := disjoint_left.mpr fun i hi hj =>
    ne (parts_separate d 2 H (mem_neighbors.mp hh).1 F (mem_neighbors.mp hf).1
      ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩)
  have sub : H ∪ F ∪ G ⊆ Frame.labels d (A.u k) :=
    union_subset (union_subset (in_plane A k hh hkh) (in_plane A k hf hkf))
      (fun i hi => Frame.mem_labels.mpr (plane_of_zero A hs T k hk i hi))
  have le := (card_le_card sub).trans (Sections.eight le_rfl d _ (A.u_ne k))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep H hh,sep F hf⟩),
    card_union_of_disjoint dis,parts_triple d _ _ (mem_neighbors.mp hh).1,
    parts_triple d _ _ (mem_neighbors.mp hf).1,size] at le
  omega

end
end MatrixAlgebras.R017773.ThreePairs
