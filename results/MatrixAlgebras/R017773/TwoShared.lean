import MatrixAlgebras.R017773.TwoLift

/-! A common preimage of the projected lines yields either full-rank
motion throughout or a fixed, nonzero common kernel. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}
variable (R : Ready d v) (hd : Module.finrank K (D d v) = 2)
variable (non : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C)

def Avoid (d : SquareAlgorithm K 21) (v : Vec 3 K) : Prop :=
  ∀ i j, v ∈ (U d i).mulVecLin.ker ⊔ (U d j).mulVecLin.ker →
    (U d i).mulVecLin.ker ⊔ (U d j).mulVecLin.ker = ⊤

theorem shared (_R : Ready d v) (outside : Avoid d v) {I : Support 21}
    (same : ∀ i ∈ I, ∀ j ∈ I, ∀ z, point d z i ∈ K ∙ point d v i →
      point d z j ∈ K ∙ point d v j)
    (move : ∀ i ∈ I, ∃ z, point d z i ∉ K ∙ point d v i) :
    (∃ k : Vec 3 K, k ≠ 0 ∧ ∀ i ∈ I, point d k i = 0) ∨
      ∀ i ∈ I, Function.Injective (U d i).mulVecLin := by
  by_cases all : ∀ i ∈ I, Function.Injective (U d i).mulVecLin
  · exact Or.inr all
  push Not at all
  obtain ⟨i,hi,h⟩ := all
  obtain ⟨k,hk,nk⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (U d i).mulVecLin.ker ≠ ⊥ from fun e => h (LinearMap.ker_eq_bot.mp e))
  change point d k i = 0 at hk
  refine Or.inl ⟨k,nk,fun j hj => ?_⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (same i hi j hj k
    (by rw [hk]; exact Submodule.zero_mem _))
  by_cases eq : c = 0
  · rw [← hc,eq,zero_smul]
  have top := outside i j (by
    refine Submodule.mem_sup.mpr ⟨c⁻¹ • k,Submodule.smul_mem _ _ hk,v - c⁻¹ • k,?_,by abel⟩
    change U d j *ᵥ (v - c⁻¹ • k) = 0
    unfold point at hc
    rw [mulVec_sub,mulVec_smul,← hc,inv_smul_smul₀ eq,sub_self])
  obtain ⟨z,hz⟩ := move i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show z ∈ (U d i).mulVecLin.ker ⊔ (U d j).mulVecLin.ker from
      by rw [top]; exact Submodule.mem_top)
  change U d i *ᵥ a = 0 at ha
  change point d b j = 0 at hb
  exfalso
  apply hz
  unfold point
  rw [mulVec_add,ha,zero_add]
  exact same j hj i hi b (by rw [hb]; exact Submodule.zero_mem _)

end
end MatrixAlgebras.R017773.TwoImage
