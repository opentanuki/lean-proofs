import MatrixAlgebras.R017773.SecondRelation

/-!
A 2-by-2 system of commuting operators over an algebraically closed field
cannot both have a nontrivial kernel and be pointwise nonsingular.
-/
namespace MatrixAlgebras.R017773.JointEigen
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.SecondRelation
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] {r : ℕ}
section
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem common (L : List (Module.End K V))
    (comm : ∀ A ∈ L, ∀ B ∈ L, ∀ x, A (B x) = B (A x))
    (S : Submodule K V) (stable : ∀ A ∈ L, ∀ x ∈ S, A x ∈ S) (nz : ∃ x ∈ S, x ≠ 0) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ A ∈ L, ∃ a : K, A x = a • x := by
  induction L generalizing S with
  | nil =>
    obtain ⟨x,hx,hn⟩ := nz
    exact ⟨x,hx,hn,by simp⟩
  | cons A L ih =>
    have ha : A ∈ A :: L := .head _
    obtain ⟨x,hx,hn⟩ := nz
    let _ : Nontrivial ↥S := ⟨⟨⟨x,hx⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
    let T := A.restrict (stable A ha)
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
    have he : A y.val = c • y.val := congrArg Subtype.val hy.apply_eq_smul
    let W := S ⊓ Module.End.eigenspace A c
    have ny : y.val ≠ 0 := fun e => (Module.End.hasEigenvector_iff.mp hy).2 (Subtype.ext e)
    have nw : ∃ y ∈ W, y ≠ 0 := ⟨y.val,⟨y.property,Module.End.mem_eigenspace_iff.mpr he⟩,ny⟩
    have sw (B) (hb : B ∈ L) (z) (hz : z ∈ W) : B z ∈ W := by
      refine ⟨stable B (.tail _ hb) z hz.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm A ha B (.tail _ hb),Module.End.mem_eigenspace_iff.mp hz.2,map_smul]
    obtain ⟨z,hz,hnz,h⟩ := ih
      (fun B hb C hc => comm B (.tail _ hb) C (.tail _ hc)) W sw nw
    refine ⟨z,hz.1,hnz,fun B hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|h'
    · exact ⟨c,Module.End.mem_eigenspace_iff.mp hz.2⟩
    · exact h B h'

omit [Module.Finite K V] [IsAlgClosed K] in
lemma singular {u : V} (nu : u ≠ 0) {a b c d : K} (h : a • (d • u) = c • (b • u)) :
    ∃ p q : K, (p ≠ 0 ∨ q ≠ 0) ∧ p * a + q * c = 0 ∧ p * b + q * d = 0 := by
  rw [smul_smul,smul_smul] at h
  have he : a*d = c*b := smul_left_injective K nu h
  by_cases nz : c ≠ 0 ∨ -a ≠ 0
  · exact ⟨c,-a,nz,by ring,by linear_combination -he⟩
  push Not at nz
  obtain ⟨rfl,ha⟩ := nz
  rw [neg_eq_zero] at ha
  by_cases nz : d ≠ 0 ∨ -b ≠ 0
  · exact ⟨d,-b,nz,by simp [ha],by ring⟩
  push Not at nz
  exact ⟨1,0,Or.inl one_ne_zero,by simp [ha],by simp [neg_eq_zero.mp nz.2]⟩

theorem block (A B C D : Module.End K V)
    (comm : ∀ U ∈ [A,B,C,D], ∀ W ∈ [A,B,C,D], ∀ u, U (W u) = W (U u))
    {x y : V} (nx : x ≠ 0) (h : A x + B y = 0) (h' : C x + D y = 0) :
    ∃ u : V, u ≠ 0 ∧ ∃ p q : K, (p ≠ 0 ∨ q ≠ 0) ∧
      p • A u + q • C u = 0 ∧ p • B u + q • D u = 0 := by
  let Δ := D.comp A - B.comp C
  have hx : x ∈ Δ.ker := by
    change D (A x) - B (C x) = 0
    have h₁ := eq_neg_of_add_eq_zero_left h
    have h₂ := eq_neg_of_add_eq_zero_left h'
    rw [h₁,h₂,map_neg,map_neg,comm D (by simp) B (by simp),sub_self]
  have inv (U) (hu : U ∈ [A,B,C,D]) (z) (hz : z ∈ Δ.ker) : U z ∈ Δ.ker := by
    change D (A z) - B (C z) = 0 at hz
    change D (A (U z)) - B (C (U z)) = 0
    rw [comm A (by simp) U hu,comm C (by simp) U hu,comm D (by simp) U hu,
      comm B (by simp) U hu,← map_sub,hz,map_zero]
  obtain ⟨u,hu,nu,s⟩ := common _ comm Δ.ker inv ⟨x,hx,nx⟩
  obtain ⟨a,ha⟩ := s A (by simp)
  obtain ⟨b,hb⟩ := s B (by simp)
  obtain ⟨c,hc⟩ := s C (by simp)
  obtain ⟨d,hd⟩ := s D (by simp)
  change D (A u) - B (C u) = 0 at hu
  rw [sub_eq_zero,ha,hc,map_smul,map_smul,hb,hd] at hu
  obtain ⟨p,q,hpq,ac,bd⟩ := singular nu hu
  refine ⟨u,nu,p,q,hpq,?_,?_⟩
  · rw [ha,hc,smul_smul,smul_smul,← add_smul,ac,zero_smul]
  · rw [hb,hd,smul_smul,smul_smul,← add_smul,bd,zero_smul]

end

omit [IsAlgClosed K] in
lemma pair {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] (two : 2 ≤ Module.finrank K V) :
    ∃ B C : V, ∀ p q : K, p ≠ 0 ∨ q ≠ 0 → p • B + q • C ≠ 0 := by
  have pos : 0 < Module.finrank K V := by omega
  have := Module.finrank_pos_iff.mp pos
  obtain ⟨B,hb⟩ := exists_ne (0 : V)
  obtain ⟨C,hc⟩ : ∃ C : V, C ∉ K ∙ B := by
    by_contra! h
    have eq : K ∙ B = ⊤ := top_unique fun x _ => h x
    have bound := finrank_span_singleton (K := K) hb
    rw [eq,finrank_top] at bound
    omega
  refine ⟨B,C,fun p q h hn => ?_⟩
  by_cases eq : q = 0
  · rw [eq,zero_smul,add_zero] at hn
    exact (smul_ne_zero (h.resolve_right (not_not.mpr eq)) hb) hn
  apply hc
  refine Submodule.mem_span_singleton.mpr ⟨q⁻¹ * -p,?_⟩
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right hn,inv_smul_smul₀ eq]

variable (d : SquareAlgorithm K r) (v : Vec 3 K)
omit [IsAlgClosed K] in
lemma test (R : Relation d v) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) {u : Vec 3 K} (hu : u ≠ 0) (B : ↥(Z d v))
    (h₁ : X d v u B R.z = 0) (h₂ : X d v u B R.w = 0) : B = 0 := by
  have hz : (second_product d v u B).val = 0 := Family.matrix_zero R.hz R.lv R.lw
    hv R.nw h₁ (second_product d v u B).property h₂
  apply second_zero d v cov hp hu
  intro i
  rw [← second_eval]
  change External.betaForm d i (second_product d v u B).val = 0
  rw [hz,map_zero]

/-- After any identification of the two copies of 3-space, the
second-conductor matrices cannot all commute. -/
theorem impossible (R : Relation d v) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (two : 2 ≤ Module.finrank K (Z d v))
    (J : Vec 3 K ≃ₗ[K] Vec 3 K)
    (comm : ∀ A ∈ P (E d v), ∀ B ∈ P (E d v), ∀ u : Vec 3 K,
      A *ᵥ J (B *ᵥ u) = B *ᵥ J (A *ᵥ u)) : False := by
  obtain ⟨B,C,nz⟩ := pair (K := K) (V := ↥(Z d v)) two
  let f (A : Mat K) : Module.End K (Vec 3 K) := J.toLinearMap.comp A.mulVecLin
  let g (D : ↥(Z d v)) (z : Vec 3 K) := f (Left.lift d v D z)
  have h (D z u) : g D z u = J (X d v u D z) := by
    change J (Left.lift d v D z *ᵥ u) = _
    rw [Left.applied]
  let L := [g B R.z,g B R.w,g C R.z,g C R.w]
  have mem (A) (ha : A ∈ L) : ∃ M ∈ P (E d v), A = f M := by
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> exact ⟨_,Left.lift_mem d v _ _,rfl⟩
  have cm (A) (ha : A ∈ L) (D) (hd : D ∈ L) (u) : A (D u) = D (A u) := by
    obtain ⟨M,hm,rfl⟩ := mem A ha
    obtain ⟨N,hn,rfl⟩ := mem D hd
    exact congrArg J (comm M hm N hn u)
  have kill (D) : g D R.z R.x + g D R.w R.y = 0 := by
    rw [h,h,← map_add,R.eq,map_zero]
  obtain ⟨u,nu,p,q,hn,eq₁,eq₂⟩ := block _ _ _ _ cm R.nx (kill B) (kill C)
  have zero (z) (eq : p • g B z u + q • g C z u = 0) :
      X d v u (p • B + q • C) z = 0 := by
    rw [h,h,← map_smul,← map_smul,← map_add] at eq
    have e := J.injective (eq.trans (map_zero J).symm)
    unfold X
    rw [map_add,map_smul,map_smul,Submodule.coe_add,Submodule.coe_smul,
      Submodule.coe_smul,add_mulVec,smul_mulVec,smul_mulVec]
    exact e
  exact nz p q hn (test d v R hv hp cov nu _ (zero _ eq₁) (zero _ eq₂))

end
end MatrixAlgebras.R017773.JointEigen
