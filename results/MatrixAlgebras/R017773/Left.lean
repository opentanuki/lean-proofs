import MatrixAlgebras.R017773.Family

/-!
If e ≥ 5 and z ≥ 2, all maps supplied by second-conductor words
would be proportional to one isomorphism A. For each nonzero u
the products would fill the entire two-space (A u) ⊗ v⊥. All second
factors would then have rank at most one.
-/
namespace MatrixAlgebras.R017773.Left
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def lift (B : ↥(Z d v)) (w : Vec 3 K) : Mat K :=
  of fun i a => ((B.val.1 a).val *ᵥ w) i

theorem applied (B : ↥(Z d v)) (w u : Vec 3 K) :
    lift d v B w *ᵥ u = X d v u B w := by
  change _ = (∑ a, u a • B.val.1 a : ↥(evaluate v).ker).val *ᵥ w
  rw [Submodule.coe_sum,Matrix.sum_mulVec]
  funext i
  simp only [lift,Matrix.mulVec,dotProduct,of_apply,Finset.sum_apply,Submodule.coe_smul,
    Matrix.smul_apply,smul_eq_mul,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma lift_mem (B : ↥(Z d v)) (w : Vec 3 K) : lift d v B w ∈ P (E d v) := by
  intro T ht u z
  rw [applied,applied]
  exact Joint.sym d v ht B w u z

lemma span (h : Spanning d v) : Spans (E d v) := by
  intro s hs
  obtain ⟨u,B,w,hb⟩ := h s hs
  exact ⟨_,lift_mem d v B w,u,by rw [applied]; exact hb⟩

lemma detect (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (high : 2 ≤ Module.finrank K (Z d v)) : Detects (E d v) := by
  intro u hu
  have non : Z d v ≠ ⊥ := by
    intro h
    have hz := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot non
  let B : ↥(Z d v) := ⟨b,hb⟩
  by_contra! h
  have zero : (second_product d v u B).val = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec]
    exact (applied d v B (Pi.single j 1) u).symm.trans (h _ (lift_mem d v B _))
  have he : B = 0 := by
    apply second_zero d v cov hp hu
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v u B).val = 0
    rw [zero,map_zero]
  exact hb' (congrArg Subtype.val he)

structure Iso where
  A : Mat K
  inj : Function.Injective A.mulVecLin
  surj : Function.Surjective A.mulVecLin
  direction : ∀ u B w, X d v u B w ∈ K ∙ (A *ᵥ u)

theorem iso [IsAlgClosed K] (high : 5 ≤ Module.finrank K (E d v)) (hs : Spanning d v)
    (hn : Detects (E d v)) : Nonempty (Iso d v) := by
  obtain ⟨A,ha,hu⟩ := hn (Pi.single 0 1) (by simp)
  have nz : A ≠ 0 := fun e => hu (by rw [e,zero_mulVec])
  have sur := Family.surject (Family.invertible high (span d v hs) hn ha nz)
  refine ⟨⟨A,LinearMap.injective_iff_surjective.mpr sur,sur,?_⟩⟩
  have bound := Family.small high (span d v hs) hn
  obtain ⟨L,hL⟩ := finrank_le_one_iff.mp bound
  intro u B w
  have sub : lift d v B w ∈ K ∙ A := by
    have a : A ∈ K ∙ L.val := Submodule.mem_span_singleton.mpr (by
      obtain ⟨c,hc⟩ := hL ⟨A,ha⟩
      exact ⟨c,congrArg Subtype.val hc⟩)
    have b : lift d v B w ∈ K ∙ L.val := Submodule.mem_span_singleton.mpr (by
      obtain ⟨c,hc⟩ := hL ⟨_,lift_mem d v B w⟩
      exact ⟨c,congrArg Subtype.val hc⟩)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp a
    have nc : c ≠ 0 := fun e => nz (hc.symm.trans (by rw [e,zero_smul]))
    exact Submodule.mem_span_singleton_trans b
      (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ nc]⟩)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp sub
  exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← smul_mulVec,hc,applied]⟩

namespace Iso
variable {d v} (Q : Iso d v)

lemma nonzero {u : Vec 3 K} (hu : u ≠ 0) : Q.A *ᵥ u ≠ 0 :=
  fun h => hu (Q.inj (h.trans (map_zero _).symm))

lemma recover {u t : Vec 3 K} (ht : t ⬝ᵥ (Q.A *ᵥ u) = 1) (B : ↥(Z d v)) :
    (second_product d v u B).val =
      vecMulVec (Q.A *ᵥ u) (row_map v t (second_product d v u B)) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Frame.outer_mulVec]
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (Q.direction u B (Pi.single j 1))
  change X d v u B (Pi.single j 1) =
    ((t ᵥ* (second_product d v u B).val) ⬝ᵥ Pi.single j 1) • _
  rw [← dotProduct_mulVec]
  change _ = (t ⬝ᵥ X d v u B (Pi.single j 1)) • _
  rw [← ha,dotProduct_smul,ht,smul_eq_mul,mul_one]

lemma fill (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (high : 2 ≤ Module.finrank K (Z d v)) {u : Vec 3 K} (hu : u ≠ 0)
    {f : Vec 3 K} (hf : f ⬝ᵥ v = 0) :
    ∃ B : ↥(Z d v), (second_product d v u B).val = vecMulVec (Q.A *ᵥ u) f := by
  obtain ⟨t,ht⟩ := normalize (Q.nonzero hu)
  let g := (row_map v t).comp (second_product d v u)
  have hz (B : ↥(Z d v)) (hb : g B = 0) : B = 0 := by
    have zero := Q.recover ht B
    change (second_product d v u B).val = vecMulVec _ (g B) at zero
    rw [hb] at zero
    apply second_zero d v cov hp hu
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v u B).val = 0
    rw [zero]
    simp
  have inj : Function.Injective g := fun B C h => sub_eq_zero.mp (hz _ (by rw [map_sub,h,sub_self]))
  have sub : g.range ≤ (Placement.row v).ker := by
    rintro _ ⟨B,rfl⟩
    change v ⬝ᵥ (t ᵥ* (second_product d v u B).val) = 0
    have e : (second_product d v u B).val *ᵥ v = 0 := (second_product d v u B).property
    rw [dotProduct_comm,← dotProduct_mulVec,e,dotProduct_zero]
  have dim : Module.finrank K (Placement.row v).ker ≤ 2 := by
    have h := (Placement.row v).finrank_range_add_finrank_ker
    have sur : Function.Surjective (Placement.row v) := by
      obtain ⟨t,ht⟩ := normalize hv
      intro a
      refine ⟨a • t,?_⟩
      change v ⬝ᵥ (a • t) = a
      rw [dotProduct_smul,dotProduct_comm,ht,smul_eq_mul,mul_one]
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self,
      show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
    omega
  have eq : g.range = (Placement.row v).ker :=
    Submodule.eq_of_le_of_finrank_le sub (by rw [LinearMap.finrank_range_of_inj inj]; exact dim.trans high)
  have mem : f ∈ g.range := by
    rw [eq]
    exact (dotProduct_comm _ _).trans hf
  obtain ⟨B,hB⟩ := mem
  exact ⟨B,(Q.recover ht B).trans (congrArg (vecMulVec (Q.A *ᵥ u)) hB)⟩

lemma into (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (high : 2 ≤ Module.finrank K (Z d v)) (i : Fin r) (u : Vec 3 K)
    (orth : u ⬝ᵥ point d v i = 0) : V d i *ᵥ (Q.A *ᵥ u) ∈ K ∙ v := by
  by_cases hu : u = 0
  · simp [hu]
  apply Extras.vector_in_line hv
  intro f hf
  obtain ⟨B,hB⟩ := Q.fill hv hp cov high hu hf
  have e : beta d (second_product d v u B).val i =
      B.val.2 i * (u ⬝ᵥ point d v i) := second_eval d v u i B
  rw [hB,Frame.eval_row,orth,mul_zero] at e
  rw [dotProduct_mulVec]
  exact e

lemma vanish (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (reg : Regular d v) (high : 2 ≤ Module.finrank K (Z d v)) (i : Fin r) (u : Vec 3 K)
    (orth : u ⬝ᵥ point d v i = 0) : V d i *ᵥ (Q.A *ᵥ u) = 0 := by
  by_contra h
  have hu : u ≠ 0 := fun e => h (by rw [e,mulVec_zero,mulVec_zero])
  have mem := Q.into hv hp cov high i u orth
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (Extras.reverse_line h mem)
  have vin : v ∈ (V d i).mulVecLin.range :=
    ⟨c • (Q.A *ᵥ u),by rw [mulVecLin_apply,mulVec_smul,hc]⟩
  obtain ⟨t,ht,ne⟩ := Internal.perpendicular (a := point d v i) hu
  have eq : t ⬝ᵥ point d v i = 0 := (dotProduct_comm _ _).trans ht
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_trans (Q.into hv hp cov high i t eq) (Extras.reverse_line h mem))
  apply ne
  apply Submodule.mem_span_singleton.mpr
  exact ⟨b,Q.inj (reg i vin (by rw [mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
    mulVecLin_apply,mulVec_smul,mulVec_smul,hb]))⟩

include Q in
lemma rank (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (reg : Regular d v) (high : 2 ≤ Module.finrank K (Z d v)) (i : Fin r) :
    (V d i).rank ≤ 1 := by
  obtain ⟨t,ht⟩ := normalize (hp i)
  choose z hz using fun j => Q.surj (Pi.single j 1)
  let s := fun j => z j ⬝ᵥ point d v i
  have eq : V d i = vecMulVec (V d i *ᵥ (Q.A *ᵥ t)) s := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have he := Q.vanish hv hp cov reg high i (z j - s j • t)
      (by rw [sub_dotProduct,smul_dotProduct,ht,smul_eq_mul,mul_one]; exact sub_self _)
    rw [mulVec_sub,mulVec_smul,mulVec_sub,mulVec_smul,sub_eq_zero] at he
    rw [Frame.outer_mulVec,dotProduct_single_one,← he]
    exact congrArg (V d i *ᵥ ·) (hz j).symm
  rw [eq]
  exact Matrix.rank_vecMulVec_le _ _

include Q in
theorem impossible (size : r ≤ 21) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (reg : Regular d v) (high : 2 ≤ Module.finrank K (Z d v)) : False := by
  have h := sum_le_sum (s := univ) fun i _ => Q.rank hv hp cov reg high i
  simp at h
  have hh := (cyclic_rank_sums d).2.1
  omega

end Iso

section
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [IsAlgClosed F]
variable {d : SquareAlgorithm F r} {v : Vec 3 F}

theorem four (size : r ≤ 21) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (reg : Regular d v) (hs : Quadrics.Stable d v)
    (high : 2 ≤ Module.finrank F (Z d v)) : Module.finrank F (E d v) ≤ 4 := by
  by_contra! h
  obtain ⟨Q⟩ := iso d v h (Joint.spanning d v hv hp cov hs high) (detect d v hp cov high)
  exact Q.impossible size hv hp cov reg high
end

end
end MatrixAlgebras.R017773.Left

