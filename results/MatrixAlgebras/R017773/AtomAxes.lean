import MatrixAlgebras.R017773.AtomStationary

/-! The restrictions of the second-factor evaluations to a single
direction have rank at most two. Only one direction can attain two. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)

abbrev Zone (a : Vec 3 K) := {i : P.J // direction P i = a}
abbrev Inputs := ↥(evaluate P.v).ker

def code (a : Vec 3 K) : Inputs P →ₗ[K] (Zone P a → K) :=
  LinearMap.pi fun i => (betaForm d i.val.val).comp (evaluate P.v).ker.subtype

def rank (a : Vec 3 K) := Module.finrank K (code P a).range

variable {P Q : Setup d s} (H : Weak P Q) {a : Vec 3 K}

def Weak.fiber (H : Weak P Q) (a : Vec 3 K) : K × K →ₗ[K] (Zone P a → K) where
  toFun w i := (H.Z.val.2 i.val * w.1 - H.W.val.2 i.val * w.2) *
    (P.u ⬝ᵥ point d P.v i.val.val)
  map_add' w v := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' c w := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

lemma Weak.evaluate (x y : Vec 3 K) (i : Zone P a) :
    H.fiber a (x ⬝ᵥ a,y ⬝ᵥ a) i = (pair P H.Z H.W (x,y)).val i.val := by
  have e (t : Vec 3 K) : t ⬝ᵥ point d P.v i.val.val =
      (P.u ⬝ᵥ point d P.v i.val.val) * (t ⬝ᵥ a) := by
    have hn := normalized P i.val
    rw [i.property] at hn
    rw [← smul_eq_mul,← dotProduct_smul,hn]
  change _ = (act P H.Z x).val i.val - (act P H.W y).val i.val
  rw [act_apply,act_apply,e x,e y]
  simp only [Weak.fiber,LinearMap.coe_mk,AddHom.coe_mk]
  ring

lemma Weak.bound (a : Vec 3 K) : rank P a + Module.finrank K (H.fiber a).ker ≤ 2 := by
  have sub : (code P a).range ≤ (H.fiber a).range := by
    rintro _ ⟨M,rfl⟩
    obtain ⟨⟨x,y⟩,he⟩ := H.onto (P.restrict.rangeRestrict M)
    refine ⟨(x ⬝ᵥ a,y ⬝ᵥ a),funext fun i => ?_⟩
    rw [H.evaluate,he]
    rfl
  have h := (H.fiber a).finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_self] at h
  exact (Nat.add_le_add_right (Submodule.finrank_mono sub) _).trans h.le

include H in
lemma Weak.two (a : Vec 3 K) : rank P a ≤ 2 := by
  have := H.bound a
  omega

lemma Weak.high (h : 2 ≤ rank P a) : H.u ⬝ᵥ a = 0 ∧ H.v ⬝ᵥ a = 0 := by
  have zero : Module.finrank K (H.fiber a).ker = 0 := by
    have := H.bound a
    omega
  have he : H.fiber a (H.u ⬝ᵥ a, H.v ⬝ᵥ a) = 0 := by
    funext i
    rw [H.evaluate]
    change (act P H.Z H.u).val i.val - (act P H.W H.v).val i.val = 0
    rw [H.relation,sub_self]
  have eq := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
    (he.trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

include H in
lemma Weak.unique {b : Vec 3 K} (ha : a ∈ rays P) (hb : b ∈ rays P)
    (h : 2 ≤ rank P a) (h' : 2 ≤ rank P b) : a = b := by
  by_contra ne
  obtain ⟨ua,va⟩ := H.high h
  obtain ⟨ub,vb⟩ := H.high h'
  apply H.nonparallel
  apply Extras.vector_in_line H.nz
  intro w hw
  rw [dotProduct_comm] at hw ⊢
  obtain ⟨r,t,rfl⟩ := plane_span H.nz (ray_ne ha) (ray_diff ha hb ne) ua ub hw
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,va,vb,smul_zero,smul_zero,add_zero]

end
end MatrixAlgebras.R017773.AtomProjection
