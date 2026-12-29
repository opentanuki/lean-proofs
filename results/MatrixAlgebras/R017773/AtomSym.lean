import MatrixAlgebras.R017773.AtomWide

/-! The common symmetrizers of the two physical operators have
dimension at most four. A row with independent outputs determines
three entries, and one further entry recovers the full symmetrizer. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
set_option synthInstance.maxSize 512

def symmetric (L : Op K) : Submodule K (Mat K) where
  carrier := {M | ∀ u v, u ⬝ᵥ (M *ᵥ L v) = v ⬝ᵥ (M *ᵥ L u)}
  zero_mem' := by intro u v; simp
  add_mem' := by intro A B ha hb u v; simp only [add_mulVec,dotProduct_add,ha u v,hb u v]
  smul_mem' := by intro c A ha u v; simp only [smul_mulVec,dotProduct_smul,ha u v]

lemma killed {L : Op K} {C : Mat K} (h : C ∈ symmetric L) {v : Vec 3 K}
    (hz : v ᵥ* C = 0) : C *ᵥ L v = 0 := by
  funext e
  have he := h (Pi.single e 1) v
  rw [single_dotProduct,one_mul,dotProduct_mulVec,hz,zero_dotProduct] at he
  exact he

lemma entry_detect {L M N : Op K} {C : Mat K} {r t u : Vec 3 K}
    (ind : L t ≠ 0) (ind' : M t ∉ K ∙ L t)
    (hr : r ⬝ᵥ N u ≠ 0) (rl : r ⬝ᵥ L t = 0) (rm : r ⬝ᵥ M t = 0)
    (hl : C ∈ symmetric L) (hm : C ∈ symmetric M) (hn : C ∈ symmetric N)
    (ht : t ᵥ* C = 0) (hu : u ⬝ᵥ (C *ᵥ N u) = 0) : C = 0 := by
  have zero (z) : u ⬝ᵥ (C *ᵥ z) = 0 := by
    obtain ⟨a,b,c,rfl⟩ := Internal.basis hr rl rm ind ind' z
    simp only [mulVec_add,mulVec_smul,dotProduct_smul,hu,
      killed hl ht,killed hm ht,smul_zero,add_zero]
  have h : C *ᵥ N u = 0 := by
    funext i
    have he := (hn (Pi.single i 1) u).trans (zero _)
    rwa [single_dotProduct,one_mul] at he
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  obtain ⟨a,b,c,he⟩ := Internal.basis hr rl rm ind ind' (Pi.single i 1)
  rw [he]
  simp only [mulVec_add,mulVec_smul,killed hl ht,killed hm ht,h,smul_zero,add_zero]

lemma sym_le {L M : Op K} (sur : Jointly L M) {t : Vec 3 K}
    (ind : L t ≠ 0) (ind' : M t ∉ K ∙ L t) :
    Module.finrank K ↥(symmetric L ⊓ symmetric M) ≤ 4 := by
  obtain ⟨r,hr,rl,rm⟩ := common_kernel (row (L t)) (row (M t))
  rw [Placement.row_apply,dotProduct_comm] at rl rm
  obtain ⟨w,hw⟩ := RayDimension.unit hr
  obtain ⟨u,v,rfl⟩ := sur w
  have ex : ∃ (N : Op K) (a : Vec 3 K), r ⬝ᵥ N a ≠ 0 ∧
      (symmetric L ⊓ symmetric M) ≤ symmetric N := by
    by_cases h : r ⬝ᵥ L u = 0
    · exact ⟨M,v,fun e => by simp [dotProduct_sub,h,e] at hw,inf_le_right⟩
    exact ⟨L,u,h,inf_le_left⟩
  obtain ⟨N,a,ha,hN⟩ := ex
  let S := symmetric L ⊓ symmetric M
  let f : ↥S →ₗ[K] Vec 3 K × K := {
    toFun C := (t ᵥ* C.val,a ⬝ᵥ (C.val *ᵥ N a))
    map_add' C D := by
      simp only [Submodule.coe_add,vecMul_add,add_mulVec,dotProduct_add,Prod.mk_add_mk]
    map_smul' c C := by
      simp only [Submodule.coe_smul,vecMul_smul,smul_mulVec,dotProduct_smul,
        RingHom.id_apply,Prod.smul_mk] }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro C he
    exact Subtype.ext (entry_detect ind ind' ha rl rm C.property.1 C.property.2 (hN C.property)
      (congrArg Prod.fst he) (congrArg Prod.snd he))
  simpa [Vec,Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj

lemma phys_model {f : P.X} {C : Mat K} (h : Models P f Q.v C) (u : Vec 3 K) (w : ↥P.B) :
    u ⬝ᵥ (C *ᵥ readout P Q w) = ∑ i : P.J, f i * (u ⬝ᵥ point d P.v i.val) * w.val i := by
  obtain ⟨T,hT⟩ := w.property
  have eq : w = P.restrict.rangeRestrict T := Subtype.ext hT.symm
  rw [eq,readout_eq]
  unfold Models at h
  simp only [dotProduct,← h,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by
    change _ = f i * (u a * point d P.v i.val a) * betaForm d i.val T.val
    ring

lemma common_sym (Z : ↥P.Z) (l : Vec 3 K) (C : Domain P) :
    ProjectedStationary.sum P l C ∈ symmetric (operator P Q Z) := by
  choose b hb using fun i : P.J => scalar (P.active _ i.property)
    ((first_zero d P.v _).mp C.property i.val)
  let f : P.X := fun i => (l ⬝ᵥ point d Q.v i.val) * b i
  have hf : Models P f Q.v (ProjectedStationary.sum P l C) := models P Q.v Q.sv C l (by
    intro i a
    unfold f
    rw [mul_assoc,← hb]
    rfl)
  intro u v
  unfold operator
  rw [LinearMap.comp_apply,LinearMap.comp_apply,phys_model P Q hf,phys_model P Q hf]
  exact sum_congr rfl fun i _ => by rw [act_apply,act_apply]; ring

lemma sum_inj : Function.Injective (ProjectedStationary.sum P P.u) := by
  intro C D he
  apply values_inj P
  funext i
  change gammaForm d i.val (ProjectedStationary.sum P P.u C) =
    gammaForm d i.val (ProjectedStationary.sum P P.u D)
  rw [he]

end
end MatrixAlgebras.R017773.AtomProjection
