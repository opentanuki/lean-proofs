import MatrixAlgebras.R017773.AtomAxes

/-! On the code of a direction supporting a test with row t, one can
read tMQ for all inputs M. The residual coordinate at any label of
the original atom can also be read. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
variable {P Q : Setup d s} {a t : Vec 3 K}

def read (P Q : Setup d s) (t : Vec 3 K) : Inputs P →ₗ[K] K :=
  (row t).comp ((evaluate Q.v).comp (evaluate P.v).ker.subtype)

lemma readable (Q : Setup d s) (ha : a ≠ 0) (h : Seen P a (vecMulVec a t)) :
    (code P a).ker ≤ (read P Q t).ker := by
  intro M hM
  obtain ⟨u,hu⟩ := RayDimension.unit ha
  rw [dotProduct_comm] at hu
  have he := projected_eval P u Q.v Q.sv M.val (vecMulVec a t)
  rw [sum_eq_zero,Frame.outer_mulVec,dotProduct_smul,hu,smul_eq_mul,mul_one] at he
  · exact he.symm
  intro i _
  by_cases hi : gammaForm d i.val (vecMulVec a t) = 0
  · rw [hi,mul_zero]
  let j : Zone P a := ⟨i,h i hi⟩
  rw [show betaForm d i.val M.val = 0 from congrFun (LinearMap.mem_ker.mp hM) j,
    mul_zero,zero_mul]

lemma accessible (hn : Q.v ∉ K ∙ P.v) (w : Vec 3 K) : ∃ M : Inputs P, M.val *ᵥ Q.v = w := by
  obtain ⟨u,hu,hu'⟩ := Conductor.dual P.nv hn
  refine ⟨⟨vecMulVec w u,by
    change vecMulVec w u *ᵥ P.v = 0
    rw [Frame.outer_mulVec,hu,zero_smul]⟩,?_⟩
  change vecMulVec w u *ᵥ Q.v = w
  rw [Frame.outer_mulVec,hu',one_smul]

lemma equal_kernel {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {f : Inputs P →ₗ[K] V} (le : rank P a ≤ Module.finrank K V)
    (sur : Function.Surjective f) (sub : (code P a).ker ≤ f.ker) :
    f.ker ≤ (code P a).ker := by
  have he := (code P a).finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at hf
  unfold rank at le
  exact (Submodule.eq_of_le_of_finrank_le sub (by omega)).ge

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable {P Q : Setup d A.y}

def residual (P : Setup d A.y) (a t : Vec 3 K) (k : X) (z : Vec 3 K) :
    Inputs P →ₗ[K] K :=
  (A.u k ⬝ᵥ a) • ((row t).comp ((evaluate z).comp (evaluate P.v).ker.subtype)) -
  gamma d k.val (vecMulVec a t) • ((betaForm d k.val).comp (evaluate P.v).ker.subtype)

lemma residual_eq (k : X) {z : Vec 3 K} (hz : A.y ⬝ᵥ z = 1)
    (h : Seen P a (vecMulVec a t)) (hx : X ∈ parts d 1) :
    (code P a).ker ≤ (residual A P a t k z).ker := by
  intro M hM
  have he := Internal.pair (d := d) (C := vecMulVec a t) (I := univ)
    (fun i hi => (hi (mem_univ _)).elim) (A.u k) z M.val
  rw [sum_eq_single_of_mem k.val (mem_univ _)] at he
  · unfold b at he
    rw [dual_entry A k k,ite_eq_left rfl,hz,mul_one,one_mul,Frame.outer_mulVec,
      dotProduct_smul,smul_eq_mul] at he
    change (A.u k ⬝ᵥ a) * (t ⬝ᵥ (M.val *ᵥ z)) -
      gamma d k.val (vecMulVec a t) * beta d M.val k.val = 0
    rw [mul_comm,← he,mul_comm,sub_self]
  intro i _ ne
  by_cases hi : i ∈ X
  · unfold b
    rw [dual_entry A k ⟨i,hi⟩,ite_eq_right
      (show k ≠ (⟨i,hi⟩ : X) from fun e => ne (congrArg Subtype.val e.symm)),zero_mul,
        zero_mul,zero_mul]
  by_cases hg : gamma d i (vecMulVec a t) = 0
  · rw [hg,mul_zero]
  let j : P.J := ⟨i,by rw [complement A P hx]; exact mem_compl.mpr hi⟩
  let p : Zone P a := ⟨j,h j hg⟩
  rw [show beta d M.val i = 0 from congrFun (LinearMap.mem_ker.mp hM) p,mul_zero,zero_mul]

end
end MatrixAlgebras.R017773.AtomProjection
