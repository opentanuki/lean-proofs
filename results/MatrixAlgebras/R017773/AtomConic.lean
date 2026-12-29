import MatrixAlgebras.R017773.AtomProduct

/-! A conic through the support of a nonzero shortened second-conductor
word must be singular. Differentiate along the original atom plane. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
open Quadrics
set_option synthInstance.maxSize 512

lemma weighted (Z : ↥P.Z) (T C : Mat K) :
    (∑ i : P.J, Z.val.2 i * form T (point d P.v i.val) (point d Q.v i.val) *
      gammaForm d i.val C) = ∑ k, (C *ᵥ operator P Q Z (column T k)) k := by
  simp_rw [sum_form]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  change _ = (C *ᵥ readout P Q (act P Z (column T k))) k
  rw [← output]
  exact sum_congr rfl fun i _ => by rw [act_apply]; ring

lemma vanish [CompleteSpace K] (st : Stable P Q) (Z : ↥P.Z) (T : Mat K)
    (h : ∀ i : P.J, Z.val.2 i ≠ 0 → form T (point d P.v i.val) (point d P.v i.val) = 0)
    (k : Fin 3) : operator P Q Z (column (T + Tᵀ) k) = 0 := by
  classical
  let I := (univ.filter fun i : P.J => Z.val.2 i ≠ 0).image Subtype.val
  have he (C : Mat K) :
      (∑ a, (C *ᵥ operator P Q Z (column (T + Tᵀ) a)) a) = 0 := by
    obtain ⟨L,hL⟩ := variation st I T (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact h j (mem_filter.mp hj).2)
    rw [← weighted,← moment_quad P Z L C]
    apply sum_congr rfl
    intro i _
    by_cases hi : Z.val.2 i = 0
    · rw [hi,zero_mul,zero_mul,zero_mul,zero_mul]
    have hit : i.val ∈ I := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rw [quad,← sum_transpose,← hL i.val hit]
    rfl
  funext e
  let C : Mat K := vecMulVec (Pi.single k 1) (Pi.single e 1)
  simpa [C,Frame.outer_mulVec,single_dotProduct,Pi.single_apply] using he C

lemma write (F : Vec 3 K →ₗ[K] Vec 3 K) (u : Vec 3 K) (e : Fin 3) :
    (F u) e = u ⬝ᵥ (fun a => F (Pi.single a 1) e) := by
  have h : (∑ a, u a • Pi.single a (1 : K)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg (fun t : Vec 3 K => t e) (congrArg F h.symm)
  rw [map_sum,Finset.sum_apply] at he
  simpa only [map_smul,Pi.smul_apply,smul_eq_mul,dotProduct] using he

lemma singular [CompleteSpace K] (st : Stable P Q) (esc : Escapes P)
    (hn : Q.v ∉ K ∙ P.v) (Z : ↥P.Z) (nz : Z ≠ 0) :
    ∃ x : Vec 3 K, x ≠ 0 ∧ ∀ T : Mat K, (∀ i : P.J, Z.val.2 i ≠ 0 →
      form T (point d P.v i.val) (point d P.v i.val) = 0) → (T + Tᵀ) *ᵥ x = 0 := by
  obtain ⟨u,hu⟩ := escape P Q esc hn nz
  obtain ⟨e,he⟩ := nonzero_coord hu
  let x : Vec 3 K := fun a => operator P Q Z (Pi.single a 1) e
  refine ⟨x,fun hz => he (by rw [write,show (fun a => operator P Q Z (Pi.single a 1) e) = x
    from rfl,hz,dotProduct_zero]),fun T h => ?_⟩
  funext k
  have hk := congrFun (vanish P Q st Z T h k) e
  rw [write] at hk
  change column (T + Tᵀ) k ⬝ᵥ x = 0 at hk
  have eq : (T + Tᵀ) k = column (T + Tᵀ) k := by
    funext j
    simp [column,add_comm]
  change (T + Tᵀ) k ⬝ᵥ x = 0
  rwa [eq]

end
end MatrixAlgebras.R017773.AtomProjection
