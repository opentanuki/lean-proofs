import MatrixAlgebras.R017773.Cubic

/-!
For a singular family the hyperplane from a rank-two member A
must include ker A. All other members send this hyperplane into
one fixed line. This uses the tangent at A and a second member B
whose image leaves im A.
-/
namespace MatrixAlgebras.R017773.Cubic
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.SecondRelation
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
variable {F : Submodule K (Mat K)} {A B : Mat K}

omit [CompleteSpace K] in
lemma upper (h : Singular A) : Module.finrank K A.mulVecLin.range ≤ 2 := by
  have small : A.mulVecLin.range ≠ ⊤ := by
    rw [ne_eq,LinearMap.range_eq_top,← LinearMap.injective_iff_surjective]
    obtain ⟨x,nx,hx⟩ := OneWord.kernel h
    exact fun inj => nx (inj (hx.trans (map_zero A.mulVecLin).symm))
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr small)
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hlt
  omega

omit [CompleteSpace K] in
lemma lower {u y : Vec 3 K} (hu : A *ᵥ u ≠ 0) (hy : A *ᵥ y ∉ K ∙ (A *ᵥ u)) :
    2 ≤ Module.finrank K A.mulVecLin.range := by
  by_contra! small
  obtain ⟨x,hx⟩ := finrank_le_one_iff.mp (show Module.finrank K A.mulVecLin.range ≤ 1 by omega)
  have mem (z) : A *ᵥ z ∈ K ∙ x.val := by
    obtain ⟨c,hc⟩ := hx ⟨_,⟨z,rfl⟩⟩
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
  exact hy (Submodule.mem_span_singleton_trans (mem y) (Extras.reverse_line hu (mem u)))

lemma tangent (all : ∀ B ∈ P F, Singular B) (ha : A ∈ P F)
    {u y : Vec 3 K} (hu : A *ᵥ u ≠ 0) (hy : A *ᵥ y ∉ K ∙ (A *ᵥ u))
    {k s : Vec 3 K} (ak : A *ᵥ k = 0) (sa : s ᵥ* A = 0)
    (hb : B ∈ P F) : s ⬝ᵥ (B *ᵥ k) = 0 := by
  let M := fun t : K => (A+t • B).mulVecLin
  have he (t z) : M t z = A *ᵥ z + t • (B *ᵥ z) := by
    rw [show M t z = (A+t • B) *ᵥ z from rfl,add_mulVec,smul_mulVec]
  have mx (t : K) : Module.finrank K (M t).range ≤ Module.finrank K (M 0).range := by
    apply le_trans (upper (all _ ((P F).add_mem ha ((P F).smul_mem t hb))))
    rw [show M 0 = A.mulVecLin by simp [M]]
    exact lower hu hy
  have cont (z) : Continuous (fun t => M t z) := by
    simp_rw [he]
    exact continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨w,hw⟩ := LocalRank.tangent M cont (Filter.Eventually.of_forall mx)
    (fun _ => B *ᵥ k) continuous_const k (fun t => by rw [he,ak,zero_add])
  rw [he,zero_smul,add_zero] at hw
  rw [← hw,dotProduct_mulVec,sa,zero_dotProduct]

omit [CompleteSpace K] in
lemma same_line (sing : Singular B) {s k z : Vec 3 K}
    (hz : s ⬝ᵥ (B *ᵥ z) ≠ 0) (nk : B *ᵥ k ≠ 0) (sk : s ⬝ᵥ (B *ᵥ k) = 0)
    {w : Vec 3 K} (sw : s ⬝ᵥ (B *ᵥ w) = 0) : B *ᵥ w ∈ K ∙ (B *ᵥ k) := by
  by_contra out
  obtain ⟨t,nt,ht⟩ := sing
  have kill (u) : (B *ᵥ u) ⬝ᵥ t = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,ht,zero_dotProduct]
  exact nt (dual_zero hz sk sw nk out (kill z) (kill k) (kill w))

/-- A singular family of cubic maps has a common compressed plane
unless it has a common kernel or a common image hyperplane. -/
theorem compression (T : Test F) (all : ∀ B ∈ P F, Singular B)
    (span : Spans F) (det : Detects F) :
    ∃ l x : Vec 3 K, l ≠ 0 ∧ x ≠ 0 ∧ ∀ B ∈ P F,
      ∀ w : Vec 3 K, l ⬝ᵥ w = 0 → B *ᵥ w ∈ K ∙ x := by
  obtain ⟨A,ha,u,y,hu,hy⟩ := two_images span det
  obtain ⟨s,ns,sa⟩ := all A ha
  obtain ⟨k,nk,ak⟩ := OneWord.kernel (all A ha)
  obtain ⟨l,nl,row⟩ := hyperplane T ha hu hy nk ak ns sa
  obtain ⟨D,hd,z,hz⟩ := span s ns
  have lk := (row D hd).2.2 (tangent all ha hu hy ak sa hd) ⟨z,hz⟩
  obtain ⟨t,ht⟩ := normalize nl
  have hit : l ⬝ᵥ t = 1 := (dotProduct_comm _ _).trans ht
  obtain ⟨p,lp,np⟩ : ∃ p : Vec 3 K, l ⬝ᵥ p = 0 ∧ A *ᵥ p ≠ 0 := by
    by_contra! h
    have eq (q : Vec 3 K) : A *ᵥ q = (l ⬝ᵥ q) • (A *ᵥ t) := by
      have e := h (q - (l ⬝ᵥ q) • t)
        (by rw [dotProduct_sub,dotProduct_smul,hit,smul_eq_mul,mul_one,sub_self])
      rwa [mulVec_sub,mulVec_smul,sub_eq_zero] at e
    exact hy (Submodule.mem_span_singleton_trans (Submodule.mem_span_singleton.mpr
      ⟨_,(eq y).symm⟩) (Extras.reverse_line hu (Submodule.mem_span_singleton.mpr ⟨_,(eq u).symm⟩)))
  have key {B} (hb : B ∈ P F) (e : Vec 3 K) (he : s ⬝ᵥ (B *ᵥ e) ≠ 0)
      (w : Vec 3 K) (hw : l ⬝ᵥ w = 0) : B *ᵥ w ∈ K ∙ (A *ᵥ p) := by
    have nb := (row B hb).2.1 e he
    have line (x) (hx : l ⬝ᵥ x = 0) := same_line (all B hb) he nb
      ((row B hb).1 k lk) ((row B hb).1 x hx)
    have plus := (P F).add_mem hb ha
    have hz' : s ⬝ᵥ ((B+A) *ᵥ e) ≠ 0 := by
      rw [add_mulVec,dotProduct_add,dotProduct_mulVec s A,sa,zero_dotProduct,add_zero]
      exact he
    have h := same_line (all _ plus) hz' ((row _ plus).2.1 e hz')
      ((row _ plus).1 k lk) ((row _ plus).1 p lp)
    rw [add_mulVec,add_mulVec,ak,add_zero] at h
    have mem : A *ᵥ p ∈ K ∙ (B *ᵥ k) := by
      simpa using (K ∙ (B *ᵥ k)).sub_mem h (line p lp)
    exact Submodule.mem_span_singleton_trans (line w hw) (Extras.reverse_line np mem)
  refine ⟨l,A *ᵥ p,nl,np,fun B hb w hw => ?_⟩
  by_cases off : s ⬝ᵥ (B *ᵥ z) = 0
  · have h := key ((P F).add_mem hb hd) z
      (by rw [add_mulVec,dotProduct_add,off,zero_add]; exact hz) w hw
    rw [add_mulVec] at h
    simpa using (K ∙ (A *ᵥ p)).sub_mem h (key hd z hz w hw)
  · exact key hb z off w hw

end
end MatrixAlgebras.R017773.Cubic
