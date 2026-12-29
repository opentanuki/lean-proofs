import MatrixAlgebras.R017773.ExteriorGeneric

/-! The rank of the wedge square of the second factors at the projection
point, in the case of a factored second-conductor element. -/

namespace MatrixAlgebras.R017773.Exterior
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.OneWord
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def Full (p : Fin r → Vec 3 K) : Prop :=
  ∀ y : Vec 3 K, (∀ i, y ⬝ᵥ p i = 0) → y = 0

lemma triple_iff (p : Fin r → Vec 3 K) :
    Full p ↔ ∃ i j k, p i ⬝ᵥ (p j ⨯₃ p k) ≠ 0 := by
  constructor
  · intro h
    by_contra! zero
    have eq (j k) : p j ⨯₃ p k = 0 :=
      h _ (fun i => (dotProduct_comm _ _).trans (zero i j k))
    obtain ⟨j,hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra! hz
      exact (show (Pi.single 0 1 : Vec 3 K) ≠ 0 by simp) (h _ (by simp [hz]))
    obtain ⟨u,hu,hu',_⟩ := common_kernel (Placement.row (p j)) (Placement.row (p j))
    apply hu
    apply h
    intro i
    have exists_c : ∃ c : K, c • p j = p i := by
      by_contra! hn
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr
        ((LinearIndependent.pair_iff' hj).mpr hn)) (eq j i)
    obtain ⟨c,hc⟩ := exists_c
    rw [← hc,dotProduct_smul,dotProduct_comm,show p j ⬝ᵥ u = 0 from hu',smul_zero]
  rintro ⟨i,j,k,ht⟩ y hy
  have hz : p j ⨯₃ p k ≠ 0 := fun e => ht (by rw [e,dotProduct_zero])
  have nj : p j ≠ 0 := fun e => hz (by simp [e])
  have nk : p k ∉ K ∙ p j := by
    rintro mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    exact hz (by rw [← hc,map_smul,cross_self,smul_zero])
  exact Family.dual_zero (show (p j ⨯₃ p k) ⬝ᵥ p i ≠ 0 by rw [dotProduct_comm]; exact ht)
    ((dotProduct_comm _ _).trans (dot_self_cross _ _))
    ((dotProduct_comm _ _).trans (dot_cross_self _ _)) nj nk
    ((dotProduct_comm _ _).trans (hy i)) ((dotProduct_comm _ _).trans (hy j))
    ((dotProduct_comm _ _).trans (hy k))

lemma cross_map (M : Mat K) (u z : Vec 3 K) :
    (u ᵥ* M) ⨯₃ (z ᵥ* M) = M.adjugate *ᵥ (u ⨯₃ z) := by
  funext a
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals simp [cross_apply,adjugate_fin_three,vecMul,mulVec,dotProduct,Fin.sum_univ_succ]; ring

lemma adj_iff {M : Mat K} (inv : ¬ Singular M) (p : Fin r → Vec 3 K) :
    Full (fun i => M.adjugate *ᵥ p i) ↔ Full p := by
  have unit : IsUnit M := Matrix.vecMul_injective_iff_isUnit.mp (bijective inv).1
  have u : IsUnit M.adjugate := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_adjugate]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).pow _
  constructor
  · intro h z hz
    obtain ⟨x,hx⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr u z
    change x ᵥ* M.adjugate = z at hx
    have he := h x (fun i => (dotProduct_mulVec _ _ _).trans (by rw [hx]; exact hz i))
    rw [← hx,he,zero_vecMul]
  · intro h z hz
    have he := h (z ᵥ* M.adjugate) (fun i => (dotProduct_mulVec _ _ _).symm.trans (hz i))
    exact Matrix.vecMul_injective_of_isUnit u (he.trans (zero_vecMul _).symm)

lemma separate {M : Submodule K (Vec 3 K)} {v : Vec 3 K} (hv : v ∉ M) :
    ∃ t : Vec 3 K, t ⬝ᵥ v ≠ 0 ∧ ∀ y ∈ M, t ⬝ᵥ y = 0 := by
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let t := fun j => f (Pi.single j 1)
  have eq (x : Vec 3 K) : t ⬝ᵥ x = f x := by
    have h : ∑ j, x j • (Pi.single j 1 : Vec 3 K) = x := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    have e := congrArg f h
    rw [map_sum] at e
    exact (sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]).trans e
  refine ⟨t,by rw [eq]; exact hf,fun y hy => ?_⟩
  rw [eq]
  exact (show f y ∈ (⊥ : Submodule K K) by rw [← hz]; exact ⟨y,hy,rfl⟩)

def skew : Mat K →ₗ[K] Vec 3 K where
  toFun T := ![T 1 2 - T 2 1,T 2 0 - T 0 2,T 0 1 - T 1 0]
  map_add' T L := by
    funext i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    all_goals simp; ring
  map_smul' c T := by
    funext i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    all_goals simp [mul_sub]

lemma skew_outer (p q : Vec 3 K) : skew (vecMulVec p q) = p ⨯₃ q := rfl

def extract (t : Vec 3 K) (A : Mat K) : Triple K →ₗ[K] Vec 3 K where
  toFun T := skew ((∑ c, t c • T c) * A)
  map_add' T L := by simp [smul_add,sum_add_distrib,Matrix.add_mul]
  map_smul' c T := by
    simp only [Pi.smul_apply,RingHom.id_apply]
    simp_rw [smul_comm (t _) c]
    rw [← Finset.smul_sum,Matrix.smul_mul,map_smul]

lemma extract_pure (t : Vec 3 K) (A : Mat K) (w : Vec 3 K) (T : Mat K) :
    extract t A (fun c => w c • T) = (t ⬝ᵥ w) • skew (T * A) := by
  simp only [extract,LinearMap.coe_mk,AddHom.coe_mk,smul_smul,← Finset.sum_smul,dotProduct]
  rw [Matrix.smul_mul,map_smul]

lemma extract_label (d : SquareAlgorithm K r) (v t : Vec 3 K) (A : Mat K) (i : Fin r) :
    extract t A (Five.Y d v i) = (point d v i) ⨯₃ ((t ᵥ* V d i) ᵥ* A) := by
  have eq : ∑ c, t c • Five.Y d v i c = vecMulVec (point d v i) (t ᵥ* V d i) := by
    ext a e
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Five.Y,vecMulVec_apply,vecMul,
      dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change skew ((_ : Mat K) * A) = _
  rw [eq,Matrix.vecMulVec_mul,skew_outer]

lemma full_projected (d : SquareAlgorithm K r) {v t : Vec 3 K} (ht : t ⬝ᵥ v ≠ 0)
    {A : Mat K} (inv : ¬ Singular A) :
    Full (fun i => (point d v i) ⨯₃ ((t ᵥ* V d i) ᵥ* A)) := by
  intro z hz
  have test (x y : Vec 3 K) : z ⬝ᵥ (x ⨯₃ y) = 0 := by
    obtain ⟨s,hs⟩ := (bijective inv).2 y
    change s ᵥ* A = y at hs
    let C := vecMulVec x s
    have eq : ∑ i, gamma d i C • Five.Y d v i = fun b => v b • C := by
      funext b
      ext a e
      simp only [Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Five.Y,Matrix.smul_apply,smul_eq_mul,
        vecMulVec_apply]
      rw [← projected_identity d]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    have key := congrArg (extract t A) eq
    rw [map_sum,extract_pure] at key
    change _ = (t ⬝ᵥ v) • skew (vecMulVec x s * A) at key
    rw [Matrix.vecMulVec_mul,hs,skew_outer] at key
    have hdot := congrArg (Placement.row z) key
    rw [map_sum,map_smul,smul_eq_mul] at hdot
    apply (mul_eq_zero.mp (show (t ⬝ᵥ v) * (z ⬝ᵥ (x ⨯₃ y)) = 0 from ?_)).resolve_left ht
    rw [← Placement.row_apply z,← hdot]
    exact sum_eq_zero fun i _ => by rw [map_smul,map_smul,extract_label,Placement.row_apply,hz,smul_zero]
  funext i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · simpa [cross_apply,vec3_dotProduct] using! test ![0,1,0] ![0,0,1]
  · simpa [cross_apply,vec3_dotProduct] using! test ![0,0,1] ![1,0,0]
  · simpa [cross_apply,vec3_dotProduct] using! test ![1,0,0] ![0,1,0]

end
end MatrixAlgebras.R017773.Exterior

