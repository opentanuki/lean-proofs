import MatrixAlgebras.R017773.AtomGeneric

/-! Products of the second conductor map to the restricted second-factor
code. Evaluation at Q projects that code onto the physical three-space
with kernel exactly the original two-space of row words. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
set_option synthInstance.maxSize 512

def act (Z : ↥P.Z) : Vec 3 K →ₗ[K] ↥P.B where
  toFun u := ∑ a, u a • Z.val.1 a
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

lemma act_apply (Z : ↥P.Z) (u : Vec 3 K) (i : P.J) :
    (act P Z u).val i = Z.val.2 i * (u ⬝ᵥ point d P.v i.val) := by
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Finset.sum_apply,
    Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,P.z_apply,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def readout : ↥P.B →ₗ[K] Vec 3 K where
  toFun h e := ∑ i : P.J, point d Q.v i.val 0 * h.val i *
    gammaForm d i.val (vecMulVec (Pi.single 0 1) (Pi.single e 1))
  map_add' f g := by
    funext e
    simp only [Pi.add_apply,Submodule.coe_add,mul_add,add_mul,sum_add_distrib]
  map_smul' c f := by
    funext e
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma readout_eq (M : ↥(evaluate P.v).ker) :
    readout P Q (P.restrict.rangeRestrict M) = M.val *ᵥ Q.v := by
  funext e
  let C : Mat K := vecMulVec (Pi.single 0 1) (Pi.single e 1)
  change ∑ i : P.J, point d Q.v i.val 0 * betaForm d i.val M.val * gammaForm d i.val C = _
  rw [P.eval Q.v Q.sv]
  unfold C
  rw [Frame.outer_mulVec,single_dotProduct,one_mul,Pi.smul_apply,Pi.single_eq_same,
    smul_eq_mul,mul_one]

lemma readout_zero (hn : Q.v ∉ K ∙ P.v) (h : ↥P.B) (hz : readout P Q h = 0) :
    h.val ∈ P.Y := by
  obtain ⟨M,hM⟩ := h.property
  have eq : h = P.restrict.rangeRestrict M := Subtype.ext hM.symm
  rw [eq,readout_eq] at hz
  obtain ⟨u,hu,hu'⟩ := Conductor.dual P.nv hn
  obtain ⟨x,hx⟩ := Conductor.lift_shape P.ns P.nv hn P.sv Q.sv hu hu' M.val M.property
  rw [hz,zero_vecMulVec,zero_add] at hx
  refine ⟨x,?_⟩
  funext i
  rw [P.row_apply,← hx,← hM]
  rfl

lemma readout_surj (hn : Q.v ∉ K ∙ P.v) : Function.Surjective (readout P Q) := by
  obtain ⟨u,hu,hu'⟩ := Conductor.dual P.nv hn
  intro v
  let M : ↥(evaluate P.v).ker := ⟨vecMulVec v u,by
    change vecMulVec v u *ᵥ P.v = 0
    rw [Frame.outer_mulVec,hu,zero_smul]⟩
  refine ⟨_,(readout_eq P Q M).trans ?_⟩
  change vecMulVec v u *ᵥ Q.v = v
  rw [Frame.outer_mulVec,hu',one_smul]

lemma output (h : ↥P.B) (C : Mat K) (a : Fin 3) :
    ∑ i : P.J, point d Q.v i.val a * h.val i * gammaForm d i.val C =
      (C *ᵥ readout P Q h) a := by
  obtain ⟨M,hM⟩ := h.property
  have eq : h = P.restrict.rangeRestrict M := Subtype.ext hM.symm
  rw [eq,readout_eq]
  exact P.eval Q.v Q.sv a M.val C

def operator (Z : ↥P.Z) := (readout P Q).comp (act P Z)

def Escapes : Prop := ∀ Z : ↥P.Z, Z ≠ 0 → ∃ a, (Z.val.1 a).val ∉ P.Y

lemma escape (h : Escapes P) (hn : Q.v ∉ K ∙ P.v) {Z : ↥P.Z} (nz : Z ≠ 0) :
    ∃ v, operator P Q Z v ≠ 0 := by
  obtain ⟨a,ha⟩ := h Z nz
  refine ⟨Pi.single a 1,fun eq => ha (readout_zero P Q hn _ ?_)⟩
  change readout P Q (act P Z (Pi.single a 1)) = 0 at eq
  simpa [act,Pi.single_apply,ite_smul] using eq

lemma no_zero_product (h : Escapes P) (gen : P.Strong)
    {u : Vec 3 K} (hu : u ≠ 0) (Z : ↥P.Z) (hz : act P Z u = 0) : Z = 0 := by
  by_contra nz
  obtain ⟨a,ha⟩ := h Z nz
  obtain ⟨M,hM⟩ := (Z.val.1 a).property
  obtain ⟨x,hx⟩ := gen u hu M.val (by
    intro i hi h'
    let j : P.J := ⟨i,hi⟩
    have he := act_apply P Z u j
    rw [hz,Submodule.coe_zero,Pi.zero_apply] at he
    change P.restrict M j = 0
    rw [hM,P.z_apply,(mul_eq_zero.mp he.symm).resolve_right h',zero_mul])
  apply ha
  refine ⟨x,?_⟩
  funext i
  rw [P.row_apply,← hx,← hM]
  rfl

end
end MatrixAlgebras.R017773.AtomProjection
