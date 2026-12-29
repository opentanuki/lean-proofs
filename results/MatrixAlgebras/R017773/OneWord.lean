import MatrixAlgebras.R017773.Left

/-!
If the physical space has dimension at least five, a single
nonzero second-conductor word already forces an isomorphism.
This handles the possibility that all its output columns are
contained in a fixed plane. -/
namespace MatrixAlgebras.R017773.OneWord
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family
noncomputable section
variable {K : Type*} [Field K] {F : Submodule K (Mat K)}

lemma decompose {a u y z : Vec 3 K} (hu : a ⬝ᵥ u ≠ 0)
    (ay : a ⬝ᵥ y = 0) (az : a ⬝ᵥ z = 0) (ny : y ≠ 0) (nz : z ∉ K ∙ y)
    {x : Vec 3 K} (ax : a ⬝ᵥ x = 0) : ∃ j k : K, x = j • y + k • z := by
  obtain ⟨i,j,k,h⟩ := Internal.basis hu ay az ny nz x
  rw [h,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    ay,az,smul_zero,smul_zero,add_zero,add_zero,smul_eq_mul] at ax
  rw [(mul_eq_zero.mp ax).resolve_right hu,zero_smul,zero_add] at h
  exact ⟨j,k,h⟩

lemma kernel {A : Mat K} (sing : Singular A) : ∃ u, u ≠ 0 ∧ A *ᵥ u = 0 := by
  by_contra! hn
  have inj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x hx => by_contra fun nx => hn x nx hx
  obtain ⟨s,hs,hsa⟩ := sing
  apply hs
  funext i
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp inj (Pi.single i 1)
  have he := dotProduct_mulVec s A u
  change A *ᵥ u = Pi.single i 1 at hu
  rw [hu,hsa,dotProduct_single_one,zero_dotProduct] at he
  exact he

lemma line (high : 5 ≤ Module.finrank K F) (hd : Detects F)
    {A : Mat K} (ha : A ∈ P F) (sing : Singular A) {y : Vec 3 K} (hy : A *ᵥ y ≠ 0)
    (z : Vec 3 K) : A *ᵥ z ∈ K ∙ (A *ᵥ y) := by
  by_cases span : Spans F
  · exact image_line high span ha sing hy z
  by_contra nz
  unfold Spans at span
  push Not at span
  obtain ⟨s,hs,hs'⟩ := span
  obtain ⟨w,hw⟩ := normalize hs
  have hit : s ⬝ᵥ w ≠ 0 := by rw [dotProduct_comm,hw]; exact one_ne_zero
  obtain ⟨u,hu,hu'⟩ := kernel sing
  obtain ⟨B,hb,bu⟩ := hd u hu
  obtain ⟨t,ht⟩ : ∃ t, A *ᵥ t ∉ K ∙ (B *ᵥ u) := by
    by_contra! h
    exact nz (Submodule.mem_span_singleton_trans (h z) (Extras.reverse_line hy (h y)))
  obtain ⟨T,hT,n,tt,w₀,w₁,w₂⟩ := four high t (Pi.single 0 1) (Pi.single 1 1)
    (Pi.single 2 1) (A *ᵥ t) w w w
  have kill (b) : u ⬝ᵥ (T *ᵥ (B *ᵥ b)) = 0 := by
    obtain ⟨j,k,hjk⟩ := decompose hit (hs' _ ha y) (hs' _ ha z) hy nz (hs' _ hb b)
    rw [hjk,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,ha T hT u y,ha T hT u z,hu',mulVec_zero,dotProduct_zero,
      dotProduct_zero,smul_zero,smul_zero,add_zero]
  have tu : T *ᵥ (B *ᵥ u) = 0 := by
    funext i
    have h := kill (Pi.single i 1)
    rwa [hb T hT,single_dotProduct,one_mul] at h
  have zero : T *ᵥ (A *ᵥ t) = 0 := by
    funext i
    obtain ⟨j,k,hjk⟩ := decompose hit (hs' _ hb u) (hs' _ ha t) bu ht (hs' _ ha (Pi.single i 1))
    have h := ha T hT (Pi.single i 1) t
    rw [single_dotProduct,one_mul,hjk,mulVec_add,mulVec_smul,mulVec_smul,tu,smul_zero,
      zero_add,dotProduct_smul,tt,smul_zero] at h
    exact h
  have tw : T *ᵥ w = 0 := by
    simp only [single_dotProduct,one_mul] at w₀ w₁ w₂
    funext i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact w₀
    · exact w₁
    · exact w₂
  exact n (matrix_zero hit (hs' _ hb u) (hs' _ ha t) bu ht tw tu zero)

def Thick (F : Submodule K (Mat K)) : Prop :=
  ∀ x : Vec 3 K, x ≠ 0 → ∃ A ∈ P F, ∃ u, A *ᵥ u ∉ K ∙ x

theorem spans (high : 5 ≤ Module.finrank K F) (hd : Detects F)
    (thick : Thick F) : Spans F := by
  by_contra h
  unfold Spans at h
  push Not at h
  obtain ⟨s,hs,h⟩ := h
  have sing (A) (ha : A ∈ P F) : Singular A := by
    refine ⟨s,hs,?_⟩
    funext j
    have zero := h A ha (Pi.single j 1)
    rwa [dotProduct_mulVec,dotProduct_single_one] at zero
  obtain ⟨A,ha,hx⟩ := hd s hs
  obtain ⟨u,hu,hu'⟩ := kernel (sing A ha)
  have one (B) (hb : B ∈ P F) (hn : B *ᵥ u ≠ 0) (q : Vec 3 K) : B *ᵥ q ∈ K ∙ (A *ᵥ s) := by
    have h₁ := line high hd hb (sing _ hb) hn
    have plus := (P F).add_mem ha hb
    have he : (A + B) *ᵥ u = B *ᵥ u := by rw [add_mulVec,hu',zero_add]
    have h₂ := line high hd plus (sing _ plus) (y := u) (by rw [he]; exact hn) s
    rw [he,add_mulVec] at h₂
    have h₃ : A *ᵥ s ∈ K ∙ (B *ᵥ u) := by
      simpa using (K ∙ (B *ᵥ u)).sub_mem h₂ (h₁ s)
    exact Submodule.mem_span_singleton_trans (h₁ q) (Extras.reverse_line hx h₃)
  obtain ⟨D,hD,hn⟩ := hd u hu
  obtain ⟨B,hb,q,hq⟩ := thick _ hx
  apply hq
  by_cases zero : B *ᵥ u = 0
  · have plus := one (B+D) ((P F).add_mem hb hD) (by rw [add_mulVec,zero,zero_add]; exact hn) q
    rw [add_mulVec] at plus
    simpa using (K ∙ (A *ᵥ s)).sub_mem plus (one D hD hn q)
  · exact one B hb zero q

variable {r : ℕ} (d : SquareAlgorithm K r) (v : Vec 3 K)

lemma thick (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (B : ↥(Z d v)) (hb : B ≠ 0) : Thick (E d v) := by
  intro x hx
  by_contra! h
  obtain ⟨t,ht⟩ := normalize hx
  let g : Vec 3 K →ₗ[K] ↥(evaluate v).ker := {
    toFun u := second_product d v u B
    map_add' u w := by simp [second_product,add_smul,sum_add_distrib]
    map_smul' c u := by simp [second_product,mul_smul,Finset.smul_sum] }
  let f := (row_map v t).comp g
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    by_contra hn
    have zero : (second_product d v u B).val = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have mem := h _ (Left.lift_mem d v B (Pi.single j 1)) u
      rw [Left.applied] at mem
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
      have hz : t ⬝ᵥ X d v u B (Pi.single j 1) = 0 := by
        unfold X
        rw [dotProduct_mulVec]
        change f u ⬝ᵥ Pi.single j 1 = 0
        rw [hu,zero_dotProduct]
      rw [← ha,dotProduct_smul,ht,smul_eq_mul,mul_one] at hz
      rw [zero_mulVec]
      exact ha.symm.trans (by rw [hz,zero_smul])
    apply hb
    apply second_zero d v cov hp hn
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v u B).val = 0
    rw [zero,map_zero]
  obtain ⟨i,hi⟩ := nonzero_coord hv
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp inj (Pi.single i 1)
  have hz : f u ⬝ᵥ v = 0 := by
    change (t ᵥ* (g u).val) ⬝ᵥ v = 0
    rw [← dotProduct_mulVec,show (g u).val *ᵥ v = 0 from (g u).property,dotProduct_zero]
  rw [hu,single_dotProduct,one_mul] at hz
  exact hi hz

structure Factor where
  A : Mat K
  valid : A ∈ P (E d v)
  inv : ¬ Singular A
  f : Vec 3 K
  ne : f ≠ 0
  kill : f ⬝ᵥ v = 0
  word : Fin r → K
  eval : ∀ i, (f ᵥ* V d i) ᵥ* A = word i • point d v i

theorem factor [IsAlgClosed K] (high : 5 ≤ Module.finrank K (E d v))
    (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (B : ↥(Z d v)) (hb : B ≠ 0) : Nonempty (Factor d v) := by
  have detect : Detects (E d v) := by
    intro u hu
    by_contra! h
    have zero : (second_product d v u B).val = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [zero_mulVec]
      exact (Left.applied d v B (Pi.single j 1) u).symm.trans (h _ (Left.lift_mem d v B _))
    apply hb
    apply second_zero d v cov hp hu
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v u B).val = 0
    rw [zero,map_zero]
  have span := spans high detect (thick d v hv hp cov B hb)
  obtain ⟨A,ha,hu⟩ := detect _ hv
  have nz : A ≠ 0 := fun e => hu (by rw [e,zero_mulVec])
  have small := Family.small high span detect
  have eq : K ∙ A = P (E d v) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha)
    · rw [finrank_span_singleton nz]; exact small
  have entry (j) : Left.lift d v B (Pi.single j 1) ∈ K ∙ A := by
    rw [eq]; exact Left.lift_mem _ _ _ _
  choose f hf using fun j => Submodule.mem_span_singleton.mp (entry j)
  have free (u) : (second_product d v u B).val = vecMulVec (A *ᵥ u) f := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Frame.outer_mulVec,dotProduct_single_one,← smul_mulVec,hf,Left.applied]
    rfl
  have non : f ≠ 0 := by
    intro e
    apply hb
    apply second_zero d v cov hp hv
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v v B).val = 0
    simp [free,e]
  have kill : f ⬝ᵥ v = 0 := by
    have h : (second_product d v v B).val *ᵥ v = 0 := (second_product d v v B).property
    rw [free,Frame.outer_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_right hu
  refine ⟨⟨A,ha,Family.invertible high span detect ha nz,f,non,kill,B.val.2,?_⟩⟩
  intro i
  funext a
  let u : Vec 3 K := Pi.single a 1
  have he : beta d (second_product d v u B).val i = B.val.2 i * (u ⬝ᵥ point d v i) :=
    second_eval d v u i B
  rw [free,Frame.eval_row,dotProduct_mulVec] at he
  simpa [u,dotProduct_single,single_dotProduct] using he

end
end MatrixAlgebras.R017773.OneWord

