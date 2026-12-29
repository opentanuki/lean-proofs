import MatrixAlgebras.R017773.RowRectangular

/-! Excluding one-dimensional row support of a planar conductor.
The evaluations at six independent first labels leave two extra
labels. Killing one of the two forces the remaining nonzero second
evaluations to occur on a single projected ray. -/
namespace MatrixAlgebras.R017773.PlaneSpace
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
variable {d : SquareAlgorithm K 21} {v s : Vec 3 K} {C : Triple K}
variable {G J : Support 21}
variable (P : SingleRow d v s C G J)

open scoped Classical
include P
lemma one (stable : Quadrics.Stable d v) (none : ¬ (parts d 2).Nonempty)
    {i : Fin 21} (hi : i ∈ G \ J) :
    (J.filter fun k => point d v k ∈ K ∙ point d v i).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨hj,parj⟩ := mem_filter.mp hj
  obtain ⟨hk,park⟩ := mem_filter.mp hk
  by_contra ne
  have ij : i ≠ j := fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hj)
  have ik : i ≠ k := fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hk)
  have par := Extras.reverse_line (P.hp j) parj
  obtain ⟨fj,fk⟩ := PairLines.common stable (P.hp j) (P.hp k)
    (Submodule.mem_span_singleton_trans park par) (P.ind j hj k hk ne)
  have fi (z) : U d i *ᵥ z ∈ K ∙ point d v j := by
    by_cases h : U d i ∈ K ∙ U d j
    · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
      rw [← hc,smul_mulVec]
      exact Submodule.smul_mem _ _ (fj z)
    exact (PairLines.common stable (P.hp j) (P.hp i) par h).2 z
  apply none
  refine ⟨{i,j,k},TripleRigidity.columns (d := d) (P.hp j) {i,j,k}
    (by simp [ij,ik,ne]) ?_⟩
  intro t ht z
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact fi z
  · exact fj z
  exact fk z

lemma vanish {i j : Fin 21} (h : G \ J = {i,j}) (n : G.card = 8)
    (k : Fin 21) (hk : k ∈ G)
    (ki : point d v k ∉ K ∙ point d v i) (kj : point d v k ∉ K ∙ point d v j)
    (B : Mat K) (hb : ∀ z, s ⬝ᵥ (B *ᵥ z) = 0) :
    beta d B k = 0 := by
  obtain ⟨u,ui,uk⟩ := Conductor.dual (P.hp i) ki
  obtain ⟨t,tj,tk⟩ := Conductor.dual (P.hp j) kj
  obtain ⟨M,hm,mi,r,hr,mr⟩ := independent (d := d) P.hs n i
  have mj : beta d M j ≠ 0 := by
    intro hz
    obtain ⟨a,ha⟩ := Joint.normalize (P.hp r)
    apply mr
    apply transfer P a M hm _ r hr (by rw [ha]; exact one_ne_zero)
    intro l hl
    rw [h,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact Or.inl mi
    exact Or.inl hz
  have mk : beta d M k = 0 := by
    apply transfer P t M hm _ k hk (by rw [tk]; exact one_ne_zero)
    intro l hl
    rw [h,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact Or.inl mi
    exact Or.inr tj
  let c := beta d B j / beta d M j
  have kill (z : Vec 3 K) : s ⬝ᵥ ((B - c • M) *ᵥ z) = 0 := by
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,hb,hm,smul_zero,sub_zero]
  have eval (l) : beta d (B - c • M) l = beta d B l - c * beta d M l := by
    change betaForm d l _ = _
    rw [map_sub,map_smul]; rfl
  have eq := transfer P u _ kill (by
    intro l hl
    rw [h,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact Or.inr ui
    left
    rw [eval,show c = _ from rfl,div_mul_cancel₀ _ mj,sub_self]) k hk
      (by rw [uk]; exact one_ne_zero)
  rwa [eval,mk,mul_zero,sub_zero] at eq

theorem exclude (stable : Quadrics.Stable d v) (none : ¬ (parts d 2).Nonempty) : False := by
  obtain ⟨i,j,_,h,n,_⟩ := extras P
  let A := J.filter fun k => point d v k ∈ K ∙ point d v i
  let B := J.filter fun k => point d v k ∈ K ∙ point d v j
  have ca : A.card ≤ 1 := one P stable none (i := i) (by simp [h])
  have cb : B.card ≤ 1 := one P stable none (i := j) (by simp [h])
  have both := card_union_le A B
  have sub : A ∪ B ⊆ J := union_subset (filter_subset _ _) (filter_subset _ _)
  obtain ⟨L,subL,hL⟩ := exists_subset_card_eq (s := J \ (A ∪ B)) (n := 3)
    (by rw [card_sdiff_of_subset sub,P.size]; omega)
  apply P.no
  refine ⟨L,TripleRigidity.rows (d := cycle d) P.hs L hL ?_⟩
  intro k hk z hz
  obtain ⟨kg,ne⟩ := mem_sdiff.mp (subL hk)
  have ki : point d v k ∉ K ∙ point d v i := fun he =>
    ne (mem_union_left _ (mem_filter.mpr ⟨kg,he⟩))
  have kj : point d v k ∉ K ∙ point d v j := fun he =>
    ne (mem_union_right _ (mem_filter.mpr ⟨kg,he⟩))
  rw [cycle_U]
  funext a
  have he := vanish P h n k (P.sub kg) ki kj (vecMulVec z (Pi.single a 1))
    (fun w => by rw [Frame.outer_mulVec,dotProduct_smul,hz,smul_zero])
  rw [Frame.eval_row,← dotProduct_mulVec,single_dotProduct,one_mul] at he
  exact he

end
end MatrixAlgebras.R017773.PlaneSpace

