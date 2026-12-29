import MatrixAlgebras.R017773.ClassSix

/-! Any nonzero separated row uses at least five labels. In the
two-plane configuration the only way it can use fewer than seven
is the extremal five-label case. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s) (x : Vec 3 K)

def fixedPair (u v : Vec 3 K) :
    K × K →ₗ[K] Module.Dual K (Space P x) :=
  (joined P x u v).comp (((LinearMap.fst _ _ _).smulRight (v0 P)).prod
    ((LinearMap.snd _ _ _).smulRight (v0 P)))

lemma two_relations (sep : Separated P) (nz : P.rows x ≠ 0) :
    2 + Module.finrank K (classCode P x).range ≤ (classLabels P x).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have ni := P.active _ i.property
  obtain ⟨j,hj,ne⟩ := sep x nz _ ni
  have nj := P.active _ j.property
  obtain ⟨u,uj,ui⟩ := Conductor.dual nj (fun h => ne (Extras.reverse_line ni h))
  obtain ⟨v,vi,vj⟩ := Conductor.dual ni ne
  have inj : Function.Injective (fixedPair P x u v) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have eq (k : P.J) (hk : P.rows x k ≠ 0) :
        z.1 * (u ⬝ᵥ point d P.v k.val) + z.2 * (v ⬝ᵥ point d P.v k.val) = 0 := by
      have h := joined_zero P x u v (z.1 • v0 P,z.2 • v0 P) hz _
        ((class_iff _ k).mpr hk)
      simpa only [v0,point,Submodule.coe_smul,mulVec_smul,dotProduct_smul,smul_eq_mul] using h
    exact Prod.ext (by simpa [ui,vi] using eq i hi) (by simpa [uj,vj] using eq j hj)
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (classCode P x).range
  rw [show Module.finrank K (Space P x) = (classLabels P x).card by simp [Space]] at he
  have sub : (fixedPair P x u v).range ≤ (classCode P x).range.dualAnnihilator :=
    (LinearMap.range_comp_le_range _ _).trans (joined_le P x u v)
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_self] at le
  omega

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P : Setup d A.y)

lemma three_word (hs : IsSupport d B X) (hx : X ∈ parts d 1) (nz : P.rows x ≠ 0) :
    3 ≤ Module.finrank K (classCode P x).range := by
  obtain ⟨f,fx,ft⟩ := Conductor.dual A.x_ne (away A P hs hx nz)
  let L : Vec 3 K →ₗ[K] Mat K := {
    toFun := fun u => vecMulVec u f
    map_add' := by intros; ext; simp [vecMulVec_apply,add_mul]
    map_smul' := by intros; ext; simp [vecMulVec_apply,mul_assoc] }
  have inj : Function.Injective ((classCode P x).comp L) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have zero : L z *ᵥ A.x = 0 := by
      change vecMulVec z f *ᵥ A.x = _
      rw [Frame.outer_mulVec,fx,zero_smul]
    have he := value_zero A P hx zero (x := x) hz
    change vecMulVec z f *ᵥ x = 0 at he
    rwa [Frame.outer_mulVec,ft,one_smul] at he
  have h := Submodule.finrank_mono (LinearMap.range_comp_le_range L (classCode P x))
  rw [LinearMap.finrank_range_of_inj inj,show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  exact h

lemma lower_five (hs : IsSupport d B X) (hx : X ∈ parts d 1) (sep : Separated P)
    (nz : P.rows x ≠ 0) : 5 ≤ (classLabels P x).card :=
  (Nat.add_le_add_left (three_word x A P hs hx nz) 2).trans (two_relations P x sep nz)

end
end MatrixAlgebras.R017773.RayDimension
