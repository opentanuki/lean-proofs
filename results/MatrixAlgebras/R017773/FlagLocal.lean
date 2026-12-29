import MatrixAlgebras.R017773.FlagEqual
import MatrixAlgebras.R017773.FlagOpen
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

open MatrixAlgebras.R017773.Frontier Filter Topology
omit [CompleteSpace K] [CharZero K] in
lemma cross_of_orthogonal (nv : v ≠ 0) (fv : f ⬝ᵥ v = 0) :
    ∃ s : Vec 3 K, v ⨯₃ s = f := by
  obtain ⟨b,hb⟩ := normalize nv
  exact ⟨f ⨯₃ b,by
    rw [cross_cross_eq_smul_sub_smul',dotProduct_comm v b,hb,fv,one_smul,zero_smul,sub_zero]⟩

variable [IsAlgClosed K]
def Plenty (G : SquareAlgorithm K 21 → Vec 3 K → Prop) : Prop :=
  ∀ (d : SquareAlgorithm K 21) (O : Set (Vec 3 K)), IsOpen O → O.Nonempty →
    ∃ v ∈ O, ∀ᶠ w in 𝓝 v, G d w

variable {G : SquareAlgorithm K 21 → Vec 3 K → Prop}

omit [CompleteSpace K] [CharZero K] [IsAlgClosed K] in
theorem incident_open (choice : Plenty G) (d : SquareAlgorithm K 21) :
    ∃ v w : Vec 3 K, G d v ∧
      ∀ᶠ y in 𝓝 w, G d y ∧ G (rev d) (v ⨯₃ y) := by
  obtain ⟨f,_,hf⟩ := choice (rev d) Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨z,hz,fz,_⟩ := common_kernel (Placement.row f) (Placement.row f)
  obtain ⟨t,ht⟩ := cross_of_orthogonal hz (show f ⬝ᵥ z = 0 from fz)
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp hf
  have left : Continuous fun x : Vec 3 K => x ⨯₃ t := by
    simp only [cross_apply]; fun_prop
  obtain ⟨v,hv,hv'⟩ := choice d _ (op.preimage left) ⟨z,by simpa using ht.symm ▸ mem⟩
  have right : Continuous fun y : Vec 3 K => v ⨯₃ y := by
    simp only [cross_apply]; fun_prop
  obtain ⟨w,hw,hw'⟩ := choice d _ (op.preimage right) ⟨t,hv⟩
  refine ⟨v,w,hv'.self_of_nhds,?_⟩
  filter_upwards [hw',(op.preimage right).mem_nhds hw] with y hy h
  exact ⟨hy,sub h⟩

theorem fixed_space (d : SquareAlgorithm K 21)
    (choice : Plenty G)
    (large : ∀ d v, G d v → Ready d v ∧ 3 ≤ Module.finrank K (Z d v)) :
    ∃ (L : Submodule K (Fin 21 → K)) (w : Vec 3 K), Module.finrank K L ≤ 9 ∧
      ∀ᶠ y in 𝓝 w, ∀ f : Vec 3 K, f ⬝ᵥ y = 0 → (pair d y f).range ≤ L := by
  obtain ⟨v,w,hv,hw⟩ := incident_open choice d
  have dir {d : SquareAlgorithm K 21} {x} (h : G d x) : Direction d x := by
    obtain ⟨a,b⟩ := large d x h
    exact ⟨a.generic.1,a.nonzero,a.covers,b⟩
  have stable {d : SquareAlgorithm K 21} {x} (h : G d x) := (large d x h).1.stable
  have vl (y : Vec 3 K) : (v ⨯₃ y) ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans (dot_self_cross _ _)
  refine ⟨(mixed d v).range,w,upper (dir hv)
    (asymmetric (dir hv) (dir hw.self_of_nhds.2) (vl w) (stable hv)),?_⟩
  filter_upwards [hw] with y hy
  intro f hf
  have yl : (v ⨯₃ y) ⬝ᵥ y = 0 := (dotProduct_comm _ _).trans (dot_cross_self _ _)
  have h₁ := incident (dir hv) (dir hy.2) (vl y) (stable hv) (stable hy.2)
  have h₂ := incident (dir hy.1) (dir hy.2) yl (stable hy.1) (stable hy.2)
  rw [h₁,← h₂]
  exact subset d hf

end
end MatrixAlgebras.R017773.Flags

