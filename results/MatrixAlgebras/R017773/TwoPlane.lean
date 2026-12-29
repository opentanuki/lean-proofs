import MatrixAlgebras.R017773.TwoColumn

/-! If all joint symmetrizers are singular, they have common image
plane. After taking a second member transverse to the kernel of a
rank-two member, the full physical image kills a fixed line in this
plane. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}
variable (R : Ready d v) (hd : Module.finrank K (D d v) = 2)
variable (non : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C)

def SingleRow (d : SquareAlgorithm K 21) (v : Vec 3 K) : Prop :=
  ∃ C ∈ D d v, C ≠ 0 ∧ ∃ s : Vec 3 K, s ≠ 0 ∧ ∀ u, ∃ x, combine (C:=C) u = vecMulVec x s

include R hd non in
theorem singular_case (ha : A ∈ P (E d v))
    (hu : A *ᵥ u ≠ 0) (hq : A *ᵥ q ∉ K ∙ (A *ᵥ u))
    (sing : Singular A) (det : Detects (E d v)) : SingleRow d v := by
  obtain ⟨k,nk,hk⟩ := OneWord.kernel sing
  obtain ⟨s,ns,sa⟩ := sing
  obtain ⟨B,hb,nb⟩ := det k nk
  obtain ⟨e,he⟩ := normalize ns
  have one : s ⬝ᵥ e = 1 := (dotProduct_comm _ _).trans he
  have hit : s ⬝ᵥ e ≠ 0 := one.symm ▸ one_ne_zero
  have kill (w : Vec 3 K) : s ⬝ᵥ (A *ᵥ w) = 0 := by rw [dotProduct_mulVec,sa,zero_dotProduct]
  have sb := same_plane R hd non ha hk nk sa hu hq hb
  have null (T) (hT : T ∈ E d v) : T *ᵥ (B *ᵥ k) = 0 := by
    funext i
    have h := hb T hT (Pi.single i 1) k
    obtain ⟨a,b,hb'⟩ := OneWord.decompose hit (kill u) (kill q) hu hq (sb (Pi.single i 1))
    rw [single_dotProduct,one_mul,hb',mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,
      dotProduct_smul,dotProduct_smul,ha T hT k u,ha T hT k q,hk,mulVec_zero,
      dotProduct_zero,dotProduct_zero,smul_zero,smul_zero,zero_add] at h
    exact h
  obtain ⟨w,hw⟩ : ∃ w, A *ᵥ w ∉ K ∙ (B *ᵥ k) := by
    by_contra! h
    exact hq (Submodule.mem_span_singleton_trans (h q) (Extras.reverse_line hu (h u)))
  have proportional (T) (hT : T ∈ E d v) (z) (hz : s ⬝ᵥ z = 0) :
      ∃ c : K, T *ᵥ z = c • (T *ᵥ (A *ᵥ w)) := by
    obtain ⟨a,b,rfl⟩ := OneWord.decompose hit (sb k) (kill w) nb hw hz
    exact ⟨b,by rw [mulVec_add,mulVec_smul,mulVec_smul,null T hT,smul_zero,zero_add]⟩
  obtain ⟨C,nc,zero⟩ := collapse R hd ha (q:=w)
    (fun T hT z => proportional T hT _ (kill z))
  refine ⟨C.val,C.property,fun h => nc (Subtype.ext h),s,ns,fun z => ⟨first_product d v z C *ᵥ e,?_⟩⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  let f : Vec 3 K := Pi.single i 1
  have hz : s ⬝ᵥ (f - (s ⬝ᵥ f) • e) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,one,smul_eq_mul,mul_one,sub_self]
  obtain ⟨c,hc⟩ := proportional _ (mem R C z) _ hz
  rw [mulVec_sub,mulVec_smul,zero,smul_zero,sub_eq_zero] at hc
  rw [Frame.outer_mulVec]
  exact hc

lemma two_images {F : Submodule K (Mat K)} (span : OneWord.Thick F) (sing : ∀ A ∈ P F, Singular A) (det : Detects F) :
    ∃ A ∈ P F, ∃ u y, A *ᵥ u ≠ 0 ∧ A *ᵥ y ∉ K ∙ (A *ᵥ u) := by
  by_contra! line
  obtain ⟨A,ha,na⟩ := det (Pi.single 0 1) (by simp)
  let x := A *ᵥ Pi.single 0 1
  have nx : x ≠ 0 := na
  obtain ⟨k,nk,ak⟩ := OneWord.kernel (sing A ha)
  have key (B) (hb : B ∈ P F) (nz : B *ᵥ k ≠ 0) (u) : B *ᵥ u ∈ K ∙ x := by
    have h := line (B+A) ((P F).add_mem hb ha) k (Pi.single 0 1)
      (by rw [add_mulVec,ak,add_zero]; exact nz)
    rw [add_mulVec,add_mulVec,ak,add_zero] at h
    have h' : x ∈ K ∙ (B *ᵥ k) := by
      simpa [x] using (K ∙ (B *ᵥ k)).sub_mem h (line B hb _ (Pi.single 0 1) nz)
    exact Submodule.mem_span_singleton_trans (line B hb _ _ nz) (Extras.reverse_line nx h')
  obtain ⟨D,hd,nd⟩ := det k nk
  obtain ⟨B,hb,u,hu⟩ := span x nx
  have mem : B *ᵥ u ∈ K ∙ x := by
    by_cases hz : B *ᵥ k = 0
    · have h := key (B+D) ((P F).add_mem hb hd)
        (by rw [add_mulVec,hz,zero_add]; exact nd) u
      rw [add_mulVec] at h
      simpa using (K ∙ x).sub_mem h (key D hd nd u)
    · exact key B hb hz u
  exact hu mem

end
end MatrixAlgebras.R017773.TwoImage
