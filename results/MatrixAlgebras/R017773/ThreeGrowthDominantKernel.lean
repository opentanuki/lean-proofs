import MatrixAlgebras.R017773.ThreeGrowthDominantSquares
import MatrixAlgebras.R017773.ThreeGrowthFlat

/-! If every row is aligned, the active labels lie in the kernel
of the alternating projection. Its dimension is at most eighteen,
whereas the tests already span seventeen dimensions. A linear
evaluation killing both extra copies of the test space therefore
has image contained in a plane through v. -/
namespace MatrixAlgebras.R017773.FixedCase.Setup
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Exterior
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} (P : Setup d v)

def value (A : Mat ℂ) (L : Mat ℂ →ₗ[ℂ] ℂ) : Triple ℂ →ₗ[ℂ] Vec 3 ℂ where
  toFun T b := L (T b * A)
  map_add' T S := by funext b; simp [Matrix.add_mul]
  map_smul' t T := by funext b; simp

lemma dimension {X : Type} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
    (G : X →ₗ[ℂ] Vec 3 ℂ) (F K : Submodule ℂ X) (hv : v ≠ 0)
    (sub : F ≤ K) (hF : Module.finrank ℂ F = 17) (hK : Module.finrank ℂ K ≤ 18)
    (line : F.map G ≤ ℂ ∙ v) :
    Module.finrank ℂ (ℂ ∙ v ⊔ K.map G : Submodule ℂ (Vec 3 ℂ)) ≤ 2 := by
  have h₁ := ThreeGrowth.map_dim G F
  have h₂ := ThreeGrowth.map_dim G K
  have h₃ := Submodule.finrank_mono (inf_le_inf_right G.ker sub)
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v) (K.map G)
  have h₅ := Submodule.finrank_mono (le_inf line (Submodule.map_mono sub))
  rw [finrank_span_singleton hv] at h₄
  omega

lemma plane (all : ∀ f, ∀ i ∈ P.F.G, (f ᵥ* V d i) ᵥ* P.Q.A ∈ ℂ ∙ point d v i)
    (L : Mat ℂ →ₗ[ℂ] ℂ) (kill : ∀ C ∈ E d v, L (C * P.Q.A) = 0) :
    ∃ R : Submodule ℂ (Vec 3 ℂ), v ∈ R ∧ Module.finrank ℂ R ≤ 2 ∧
      ∀ i ∈ P.F.G, value P.Q.A L (Five.Y d v i) ∈ R := by
  have hv := P.F.R.generic.1
  obtain ⟨t,ht,full⟩ := Exterior.projected P.Q P.F.R.good P.F.R.outside
  obtain ⟨i,hi⟩ := nonzero_coord hv
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let F := (three d v j k).codRestrict (H d v univ) (three_mem d v j k)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have zero : three d v j k f = 0 := congrArg Subtype.val hf
    have h₁ : f.1 = 0 := by
      simpa [three,Pi.single_apply,hij,hik,hi] using congrFun zero i
    have h₂ : f.2.1.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk] using congrFun zero j
    have h₃ : f.2.2.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk.symm] using congrFun zero k
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))
  have sub : F.range ≤ (reduction P.Q t).ker := by
    rintro _ ⟨f,rfl⟩
    change Exterior.extract t P.Q.A (three d v j k f) = 0
    let pure (x : Vec 3 ℂ) (C : Mat ℂ) := fun b => x b • C
    change Exterior.extract t P.Q.A (pure v f.1 + pure (Pi.single j 1) f.2.1.val +
      pure (Pi.single k 1) f.2.2.val) = 0
    unfold pure
    rw [map_add,map_add,extract_pure,extract_pure,extract_pure,Exterior.symm P.Q f.2.1.property,
      Exterior.symm P.Q f.2.2.property,ht,smul_zero,smul_zero,zero_smul,add_zero,add_zero]
  have dim := (reduction P.Q t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surj P.Q t full),finrank_top,
    show Module.finrank ℂ (Vec 3 ℂ) = 3 by simp [Vec]] at dim
  have hu := Physical.rank d v univ
  rw [card_univ,Fintype.card_fin] at hu
  have hF : Module.finrank ℂ F.range = 17 := by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_prod,
      show Module.finrank ℂ (Mat ℂ) = 9 by simp [Mat,Module.finrank_matrix],P.F.he]
  let G := (value P.Q.A L).comp (H d v univ).subtype
  have line : F.range.map G ≤ ℂ ∙ v := by
    rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨L (f.1 * P.Q.A),?_⟩
    funext b
    change L (f.1 * P.Q.A) * v b = L ((three d v j k f b) * P.Q.A)
    simp only [three,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_mul,Matrix.smul_mul,map_add,
      map_smul,kill _ f.2.1.property,kill _ f.2.2.property,mul_zero,add_zero,smul_eq_mul]
    exact mul_comm _ _
  refine ⟨_, (show ℂ ∙ v ≤ ℂ ∙ v ⊔ (reduction P.Q t).ker.map G from le_sup_left)
    (Submodule.mem_span_singleton_self _),dimension G _ _ hv sub hF (by omega) line,?_⟩
  intro m hm
  apply (show (reduction P.Q t).ker.map G ≤ ℂ ∙ v ⊔ (reduction P.Q t).ker.map G from
    le_sup_right)
  refine ⟨⟨_,Five.y_mem d v m⟩,?_,rfl⟩
  change Exterior.extract t P.Q.A (Five.Y d v m) = 0
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (all t m hm)
  rw [extract_label,← hc,map_smul,cross_self,smul_zero]

end
end MatrixAlgebras.R017773.FixedCase.Setup
