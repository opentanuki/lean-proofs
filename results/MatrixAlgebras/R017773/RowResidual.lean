import MatrixAlgebras.R017773.RowBasis
/-! The support of the first test occupies at least three labels.
At most two labels then realize the source plane. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x a : Vec 3 K}

namespace Cage
variable {A P} (H : Cage A P x a)
open MatrixAlgebras.R017773.Frame

def S : Support 21 := by
  classical
  exact (classLabels P x).filter fun i => gamma d i (vecMulVec a H.f) ≠ 0

def R : Support 21 := classLabels P x \ H.S

lemma sub : H.S ⊆ classLabels P x := by classical exact filter_subset _ _

lemma outside {r : Vec 3 K} (hr : r ⬝ᵥ H.w = 0) {i : Fin 21}
    (hi : i ∉ X) (hc : i ∉ classLabels P x) :
    gamma d i (vecMulVec a r) = 0 := by
  have hj : i ∈ P.J := by rw [complement A P H.hx]; exact mem_compl.mpr hi
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (H.out i (mem_sdiff.mpr ⟨hj,hc⟩))
  rw [gamma_pair,← ht,dotProduct_smul,hr,smul_zero]

lemma support : IsSupport (cycle d) (vecMulVec a H.f) H.S := by
  classical
  intro i
  change i ∈ H.S ↔ gamma d i (vecMulVec a H.f) ≠ 0
  rw [S,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra n
  by_cases hi : i ∈ X
  · have he := test_X (A := A) a ⟨i,hi⟩ H.f
    rw [H.fx,mul_zero] at he
    exact h ((mul_eq_zero.mp he).resolve_left ((H.hs _).mp hi))
  exact h (H.outside H.fw hi n)

lemma min_three : 3 ≤ H.S.card := by
  apply slice_weight _ _ _ H.support
  intro h
  have e := congrArg (fun C : Mat K => C *ᵥ x) h
  exact H.na (by simpa [outer_mulVec,H.ft] using e)

lemma beta_zero {y : Vec 3 K} (hy : H.f ⬝ᵥ y = 0)
    {i : Fin 21} (hi : i ∈ H.S) : V d i *ᵥ y = 0 := by
  funext j
  let t : Vec 3 K := Pi.single j 1
  have r : ∀ l z, ∑ i ∈ classLabels P x, b d l i z *
      (beta d (vecMulVec y t) i * gamma d i (vecMulVec a H.f)) = 0 := by
    intro l z
    have e := Internal.pair (C := vecMulVec a H.f) (d := d) (I := classLabels P x)
      (fun i hi => not_ne_iff.mp fun h => hi (H.sub ((H.support _).mpr h))) l z (vecMulVec y t)
    rw [outer_mulVec,outer_mulVec,dotProduct_smul _ _ y,hy,smul_zero,zero_smul,dotProduct_zero] at e
    simpa only [mul_assoc] using e
  have h := (mul_eq_zero.mp (H.independent r (H.sub hi))).resolve_right
    (show gamma d i (vecMulVec a H.f) ≠ 0 from (H.support i).mp hi)
  rw [eval_row,← dotProduct_mulVec] at h
  simpa [t] using h

lemma cut_sum {y : Vec 3 K} (hy : H.f ⬝ᵥ y = 0) (l z t : Vec 3 K)
    (skip : ∀ i ∈ X, b d l i z * gamma d i (vecMulVec a H.g) = 0) :
    (∑ i ∈ H.R, b d l i z * (t ⬝ᵥ (V d i *ᵥ y)) * gamma d i (vecMulVec a H.g)) =
    ((t ⬝ᵥ z) * (H.g ⬝ᵥ y)) * (l ⬝ᵥ a) := by
  have e := Internal.pair (C := vecMulVec a H.g) (d := d) (I := univ)
    (fun i hi => (hi (mem_univ _)).elim) l z (vecMulVec y t)
  simp_rw [eval_row,← dotProduct_mulVec] at e
  rw [sum_subset (subset_univ H.R) (fun i _ hi => ?_),e,outer_mulVec,outer_mulVec,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  by_cases ix : i ∈ X
  · rw [mul_right_comm,skip _ ix,zero_mul]
  by_cases mem : i ∈ classLabels P x
  · have is : i ∈ H.S := by_contra fun h => hi (mem_sdiff.mpr ⟨mem,h⟩)
    rw [H.beta_zero hy is,dotProduct_zero,mul_zero,zero_mul]
  rw [H.outside H.gw ix mem,mul_zero]

def readR : Source A.y →ₗ[K] (↥H.R → K) where
  toFun z i := b d H.u i.val z.val * gamma d i.val (vecMulVec a H.g)
  map_add' z z' := by funext i; simp [b,mulVec_add,dotProduct_add,add_mul]
  map_smul' c z := by funext i; simp [b,mulVec_smul,dotProduct_smul,mul_assoc]

lemma reduction {y : Vec 3 K} (hy : H.f ⬝ᵥ y = 0) (z : Source A.y) (t : Vec 3 K) :
    ∑ i : H.R, H.readR z i * (t ⬝ᵥ (V d i.val *ᵥ y)) = (t ⬝ᵥ z.val) * (H.g ⬝ᵥ y) := by
  have h := H.cut_sum hy H.u z.val t (by
    intro i hi
    rw [b,A.first ⟨i,hi⟩,outer_mulVec,show A.y ⬝ᵥ z.val = 0 from z.property,zero_smul,
      dotProduct_zero,zero_mul])
  rw [H.ua,mul_one,← sum_coe_sort] at h
  rw [← h]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma readR_inj : Function.Injective H.readR := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  apply Subtype.ext
  funext i
  have h := H.reduction H.fx z (Pi.single i 1)
  rw [H.gx,hz] at h
  simpa using h.symm

lemma sizes : H.S.card = 3 ∧ H.R.card = 2 ∧ Function.Surjective H.readR := by
  have n := LinearMap.finrank_le_finrank_of_injective H.readR_inj
  have m := (row A.y).finrank_range_add_finrank_ker
  have k := Submodule.finrank_le (row A.y).range
  rw [Module.finrank_self] at k
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at m
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at n
  unfold Source at n
  have h := H.min_three
  have e : H.R.card = 5 - H.S.card := by rw [R,card_sdiff_of_subset H.sub,H.five]
  refine ⟨by omega,by omega,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp H.readR_inj⟩
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
  unfold Source
  omega

end Cage

end
end MatrixAlgebras.R017773.RayDimension

