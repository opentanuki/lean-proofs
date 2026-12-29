import MatrixAlgebras.R017773.AtomConic
import MatrixAlgebras.R017773.PlanarSecond

/-! A pencil of two second-conductor words has at most one relation
among the six products. Otherwise the resulting conic is singular, and
a singular point forces a proportional pair in the relation space. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
set_option synthInstance.maxSize 512
variable (Z W : ↥P.Z)

def pair : (Vec 3 K × Vec 3 K) →ₗ[K] ↥P.B where
  toFun x := act P Z x.1 - act P W x.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel
  map_smul' c x := by simp [smul_sub]

abbrev Rel := (pair P Z W).ker

structure Independent : Prop where
  first : Z ≠ 0
  second : W ≠ 0
  ne : Z ∉ K ∙ W

lemma Independent.flip (h : Independent P Z W) : Independent P W Z := by
  refine ⟨h.second,h.first,fun e => h.ne ?_⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
  have nz : c ≠ 0 := fun hz => h.second (by rw [← hc,hz,zero_smul])
  exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ nz]⟩

lemma rel_prop (esc : Escapes P) (gen : P.Strong) (ind : Independent P Z W)
    {u v : Vec 3 K} (he : act P Z u = act P W v) {t : K} (ht : v = t • u) :
    u = 0 := by
  by_contra hu
  have zero := no_zero_product P esc gen hu (Z - t • W) (by
    apply Subtype.ext
    funext i
    have h := congrArg (fun f : ↥P.B => f.val i) he
    rw [ht,map_smul] at h
    simp only [act_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at h
    rw [act_apply]
    change (Z.val.2 i - t * W.val.2 i) * _ = 0
    rw [sub_mul,h,mul_assoc,sub_self])
  exact ind.ne (Submodule.mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp zero).symm⟩)

lemma rel_first (esc : Escapes P) (gen : P.Strong) (nw : W ≠ 0)
    (Y : ↥(Rel P Z W)) (nz : Y ≠ 0) : Y.val.1 ≠ 0 := by
  intro e
  have h : act P Z Y.val.1 - act P W Y.val.2 = 0 := Y.property
  rw [e,map_zero,zero_sub,neg_eq_zero] at h
  exact nz (Subtype.ext (Prod.ext e (by_contra fun ne =>
    nw (no_zero_product P esc gen ne W h))))

lemma rel_eq (Y : ↥(Rel P Z W)) : act P Z Y.val.1 = act P W Y.val.2 :=
  sub_eq_zero.mp Y.property

def syn (Y Y' : ↥(Rel P Z W)) : Mat K :=
  vecMulVec Y.val.1 Y'.val.2 - vecMulVec Y'.val.1 Y.val.2

lemma syn_zero (Y Y' : ↥(Rel P Z W)) (i : P.J) (hi : Z.val.2 i ≠ 0) :
    Quadrics.form (syn P Z W Y Y') (point d P.v i.val) (point d P.v i.val) = 0 := by
  have v (R : ↥(Rel P Z W)) := congrArg (fun h : ↥P.B => h.val i) (rel_eq P Z W R)
  simp only [act_apply] at v
  unfold syn Quadrics.form
  rw [sub_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm _ Y.val.1,
    dotProduct_comm _ Y'.val.1]
  apply mul_left_cancel₀ hi
  rw [mul_zero,mul_sub,← mul_assoc,mul_comm (Z.val.2 i),mul_assoc,v Y,
    ← mul_assoc (Z.val.2 i),mul_comm (Z.val.2 i),mul_assoc _ (Z.val.2 i),v Y']
  ring

def left : ↥(Rel P Z W) →ₗ[K] Vec 3 K :=
  (LinearMap.fst _ _ _).comp (Rel P Z W).subtype

def right : ↥(Rel P Z W) →ₗ[K] Vec 3 K :=
  (LinearMap.snd _ _ _).comp (Rel P Z W).subtype

lemma orthogonal (high : 2 ≤ Module.finrank K (Rel P Z W))
    (f : ↥(Rel P Z W) →ₗ[K] Vec 3 K) (x : Vec 3 K) :
    ∃ Y : ↥(Rel P Z W), Y ≠ 0 ∧ f Y ⬝ᵥ x = 0 := by
  let F := (row x).comp f
  have hn : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [Module.finrank_self]; omega)
  obtain ⟨Y,hY,nY⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨Y,nY,(dotProduct_comm _ _).trans (show x ⬝ᵥ f Y = 0 from hY)⟩

lemma root_eq {x : Vec 3 K} (Y Y' : ↥(Rel P Z W))
    (h : (syn P Z W Y Y' + (syn P Z W Y Y')ᵀ) *ᵥ x = 0) :
    (Y'.val.2 ⬝ᵥ x) • Y.val.1 - (Y.val.2 ⬝ᵥ x) • Y'.val.1 +
    ((Y.val.1 ⬝ᵥ x) • Y'.val.2 - (Y'.val.1 ⬝ᵥ x) • Y.val.2) = 0 := by
  unfold syn at h
  rw [add_mulVec,sub_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,mulVec_transpose,
    vecMul_sub,vecMul_vecMulVec,vecMul_vecMulVec,dotProduct_comm x,dotProduct_comm x] at h
  exact h

lemma root_first [CharZero K] (esc : Escapes P) (gen : P.Strong)
    (ind : Independent P Z W) (high : 2 ≤ Module.finrank K (Rel P Z W))
    {x : Vec 3 K} (h : ∀ Y Y', (syn P Z W Y Y' + (syn P Z W Y Y')ᵀ) *ᵥ x = 0)
    (Y : ↥(Rel P Z W)) : Y.val.1 ⬝ᵥ x = 0 := by
  by_contra n
  obtain ⟨U,nU,hu⟩ := orthogonal P Z W high (left P Z W) x
  change U.val.1 ⬝ᵥ x = 0 at hu
  have eq := root_eq P Z W Y U (h Y U)
  rw [hu,zero_smul,sub_zero] at eq
  have a := congrArg (fun z : Vec 3 K => z ⬝ᵥ x) eq
  rw [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    hu,smul_zero,sub_zero,zero_dotProduct,smul_eq_mul,smul_eq_mul,
    mul_comm (U.val.2 ⬝ᵥ x),← two_mul] at a
  have b := (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_left two_ne_zero)).resolve_left n
  rw [b,zero_smul,zero_sub,neg_add_eq_zero] at eq
  have e : U.val.2 = ((Y.val.1 ⬝ᵥ x)⁻¹ * (Y.val.2 ⬝ᵥ x)) • U.val.1 := by
    rw [mul_smul,eq,inv_smul_smul₀ n]
  exact rel_first P Z W esc gen ind.second U nU
    (rel_prop P Z W esc gen ind (rel_eq P Z W U) e)

end
end MatrixAlgebras.R017773.AtomProjection
