import MatrixAlgebras.R017773.Alternatives

/-! Common kernels for projections of the second conductor at incident
points and lines. A nonzero vector of the kernel forces an isomorphism
to the entire space of tests supported on that row. -/
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z : Vec 3 K}

structure Direction (d : SquareAlgorithm K 21) (v : Vec 3 K) : Prop where
  nv : v ≠ 0
  nz : ∀ i, point d v i ≠ 0
  cov : Covers d v
  three : 3 ≤ Module.finrank K (Z d v)

structure Axis (v f z : Vec 3 K) : Prop where
  nf : f ≠ 0
  fv : f ⬝ᵥ v = 0
  fz : f ⬝ᵥ z = 0
  nz : z ∉ K ∙ v

def Kills (d : SquareAlgorithm K 21) (v z u : Vec 3 K) : Prop :=
  ∀ B, X d v u B z = 0

def output (d : SquareAlgorithm K 21) (v u w : Vec 3 K) :
    ↥(Z d v) →ₗ[K] Vec 3 K :=
  (evaluate w).comp ((evaluate v).ker.subtype.comp (second_product d v u))

lemma output_sub (u t w : Vec 3 K) (a : K) (B : ↥(Z d v)) :
    output d v (u - a • t) w B = output d v u w B - a • output d v t w B := by
  change (evaluate w) ((evaluate v).ker.subtype (second_product d v (u - a • t) B)) = _
  have eq : second_product d v (u - a • t) B =
      second_product d v u B - a • second_product d v t B := by
    change (∑ i, (u i - a * t i) • B.val.1 i) = (∑ i, u i • B.val.1 i) - a • (∑ i, t i • B.val.1 i)
    rw [smul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    apply Subtype.ext
    ext j k
    simp only [Submodule.coe_smul,Submodule.coe_sub,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  rw [eq,map_sub,map_smul,map_sub,map_smul]
  rfl

lemma row_only (D : Direction d v) (H : Axis v f z) {u w : Vec 3 K}
    (kill : Kills d v z u) (fw : f ⬝ᵥ w = 1) (B : ↥(Z d v)) :
    (second_product d v u B).val = vecMulVec (output d v u w B) f := by
  obtain ⟨g,gv,gz⟩ := Conductor.dual D.nv H.nz
  obtain ⟨s,hs⟩ := Conductor.lift_shape H.nf D.nv H.nz H.fv H.fz gv gz
    (second_product d v u B).val (second_product d v u B).property
  have eq : (second_product d v u B).val = vecMulVec s f := by
    have h : (second_product d v u B).val *ᵥ z = 0 := kill B
    simpa [h] using hs
  change _ = vecMulVec ((second_product d v u B).val *ᵥ w) f
  rw [eq,Frame.outer_mulVec,fw,one_smul]

lemma onto {L : Type*} [AddCommGroup L] [Module K L] [Module.Finite K L]
    (A : L →ₗ[K] Vec 3 K) (h : 3 ≤ Module.finrank K L)
    (hz : ∀ x, A x = 0 → x = 0) : Function.Bijective A := by
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact hz
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    (show Module.finrank K (Vec 3 K) ≤ Module.finrank K L by simpa [Vec] using h)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩

lemma output_iso (D : Direction d v) (H : Axis v f z) {u w : Vec 3 K}
    (kill : Kills d v z u) (nu : u ≠ 0) (fw : f ⬝ᵥ w = 1) :
    Function.Bijective (output d v u w) := by
  refine onto (K := K) (L := ↥(Z d v)) (output d v u w) D.three ?_
  intro B hb
  apply second_zero d v D.cov D.nz nu B
  intro i
  rw [← second_eval]
  change External.betaForm d i (second_product d v u B).val = 0
  rw [row_only D H kill fw,hb]
  simp

lemma pencil {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    [Module.Finite K V] [Module.Finite K W] [IsAlgClosed K]
    (A B : V →ₗ[K] W) (high : 3 ≤ Module.finrank K V) (small : Module.finrank K W ≤ 3)
    (inj : Function.Injective A) : ∃ u : V, u ≠ 0 ∧ ∃ t : K, B u = t • A u := by
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) (small.trans high)
  have pos : 0 < Module.finrank K V := by omega
  have := Module.finrank_pos_iff.mp pos
  let e := LinearEquiv.ofBijective A
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩
  let T := e.symm.toLinearMap.comp B
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u,hu⟩ := ht.exists_hasEigenvector
  have h : e.symm (B u) = t • u := hu.apply_eq_smul
  refine ⟨u,(Module.End.hasEigenvector_iff.mp hu).2,t,?_⟩
  have a := congrArg e h
  rw [LinearEquiv.apply_symm_apply,map_smul] at a
  exact a

theorem one [IsAlgClosed K] (D : Direction d v) (H : Axis v f z)
    {u t : Vec 3 K} (hu : Kills d v z u) (ht : Kills d v z t) (nu : u ≠ 0) :
    t ∈ K ∙ u := by
  obtain ⟨w,hw⟩ := normalize H.nf
  have fw : f ⬝ᵥ w = 1 := (dotProduct_comm _ _).trans hw
  obtain ⟨B,hB,a,prop⟩ := pencil (K := K) (V := ↥(Z d v)) (W := Vec 3 K) (output d v u w) (output d v t w)
    D.three
    (by simp [Vec]) (output_iso D H hu nu fw).1
  by_contra bad
  have nz : t - a • u ≠ 0 := fun h => bad (Submodule.mem_span_singleton.mpr ⟨a,(sub_eq_zero.mp h).symm⟩)
  have kill : Kills d v z (t - a • u) := by
    intro C
    change output d v (t - a • u) z C = 0
    rw [output_sub,show output d v t z C = 0 from ht C,
      show output d v u z C = 0 from hu C,smul_zero,sub_zero]
  apply hB
  apply (output_iso D H kill nz fw).1
  rw [output_sub,prop,sub_self,map_zero]

end
end MatrixAlgebras.R017773.Flags
