import MatrixAlgebras.R017773.RayRegular

/-! In the fourteen-label case a quadratic vanishing on the stationary
directions vanishes at every point of the second conductor's support. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

lemma vanish_outside (hi : LinearIndependent K (fun i : rest P => W d i.val))
    (f : P.X) (hv : ∀ i ∈ live P, f i = 0)
    (he : ∀ C : Mat K, (∑ i : P.J, f i * gammaForm d i.val C) = 0) :
    ∀ i : P.J, f i = 0 := by
  let g : Fin 21 → K := fun i => if h : i ∈ P.J then f ⟨i,h⟩ else 0
  have hg (i : P.J) : g i.val = f i := by simp [g,i.property]
  have h₀ : ∑ i : P.J, f i • W d i.val = 0 := by
    ext a b
    let C := vecMulVec (Pi.single b (1 : K)) (Pi.single a 1)
    have hc (i : P.J) : gammaForm d i.val C = W d i.val a b := by
      change gamma d i.val C = _
      simp [C,gamma,vecMulVec_apply,Pi.single_apply]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    simpa only [hc] using he C
  have h₁ : ∑ i : rest P, g i.val • W d i.val = 0 := by
    rw [sum_coe_sort (rest P) (fun i => g i • W d i)]
    rw [sum_subset (show rest P ⊆ P.J from sdiff_subset) (fun i hi hn => ?_)]
    · rw [← sum_coe_sort P.J (fun i => g i • W d i)]
      simpa only [hg] using h₀
    have hl := not_not.mp (mt (rest_iff P ⟨i,hi⟩).mpr hn)
    rw [show g i = _ from hg ⟨i,hi⟩,hv _ hl,zero_smul]
  intro i
  by_cases h : i ∈ live P
  · exact hv _ h
  rw [← hg]
  exact Fintype.linearIndependent_iff.mp hi (fun k => g k.val) h₁ ⟨_,(rest_iff P i).mpr h⟩

def quad (F : Mat K) (p : Vec 3 K) := p ⬝ᵥ (F *ᵥ p)

def Through (F : Mat K) : Prop := ∀ a ∈ rays P, quad F a = 0

lemma through_live {F : Mat K} (hf : Through P F) (i : P.J) (hi : i ∈ live P) :
    quad F (point d P.v i.val) = 0 := by
  rw [← normalized P i,quad,mulVec_smul,dotProduct_smul,smul_dotProduct,
    show direction P i ⬝ᵥ (F *ᵥ direction P i) = 0 from
      hf _ ((rays_iff P _).mpr ⟨i,hi,rfl⟩),smul_zero,smul_zero]

variable (z : ↥P.Z)

lemma moment (a b : Fin 3) (C : Mat K) :
    ∑ i : P.J, point d P.v i.val a * (z.val.2 i * point d P.v i.val b) *
      gammaForm d i.val C = 0 := by
  obtain ⟨B,hB⟩ := (z.val.1 b).property
  have e (i : P.J) : z.val.2 i * point d P.v i.val b = betaForm d i.val B.val :=
    (P.z_apply z b i).symm.trans (congrFun hB i).symm
  simp_rw [e]
  rw [P.eval P.v P.sv,show B.val *ᵥ P.v = 0 from B.property,mulVec_zero]
  rfl

lemma conic (hi : LinearIndependent K (fun i : rest P => W d i.val)) {F : Mat K}
    (hf : Through P F) (j : P.J) (hj : z.val.2 j ≠ 0) : quad F (point d P.v j.val) = 0 := by
  let f : P.X := fun i => z.val.2 i * quad F (point d P.v i.val)
  have he (C : Mat K) : ∑ i : P.J, f i * gammaForm d i.val C = 0 := by
    calc
      _ = ∑ a, ∑ b, F a b * ∑ i : P.J,
          point d P.v i.val a * (z.val.2 i * point d P.v i.val b) * gammaForm d i.val C := by
        simp only [f,quad,dotProduct,mulVec,mul_sum,sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
      _ = 0 := by simp only [moment P z,mul_zero,sum_const_zero]
  have hv (i) (h : i ∈ live P) : f i = 0 := by simp only [f,through_live P hf i h,mul_zero]
  exact (mul_eq_zero.mp (vanish_outside P hi f hv he j)).resolve_left hj

end
end MatrixAlgebras.R017773.RayDimension
