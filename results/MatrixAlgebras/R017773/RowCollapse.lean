import MatrixAlgebras.R017773.RowResidual

/-! Both the original atom and the five-label row acquire the same
kernel on their second factors. This violates simultaneous capacity. -/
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

lemma row_kernel (i : Fin 21) (hi : i ∈ classLabels P x) : V d i *ᵥ H.w = 0 := by
  by_cases h : i ∈ H.S
  · exact H.beta_zero H.fw h
  let j : H.R := ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
  obtain ⟨z,hz⟩ := H.sizes.2.2 (Pi.single j 1)
  funext k
  have e := H.reduction H.fw z (Pi.single k 1)
  rw [hz,H.gw,mul_zero] at e
  simpa [Pi.single_apply,j] using e

lemma S_left {l : Vec 3 K} (hl : l ⬝ᵥ a = 0) {i : Fin 21} (hi : i ∈ H.S) (z : Vec 3 K) :
    b d l i z = 0 := by
  obtain ⟨E⟩ := atom_of_weight _ _ _ H.support H.sizes.1
  have zero : l ⬝ᵥ E.x = 0 := by
    obtain ⟨t,ht⟩ := Joint.normalize E.y_ne
    have e := congrArg (fun C : Mat K => l ⬝ᵥ (C *ᵥ t)) E.test
    rw [outer_mulVec,outer_mulVec,dotProduct_smul,hl,smul_zero,dotProduct_comm E.y t,
      ht,one_smul] at e
    exact e.symm
  apply mul_left_cancel₀ ((H.support _).mp hi)
  rw [mul_zero,b,← smul_eq_mul,← dotProduct_smul,← smul_mulVec]
  change l ⬝ᵥ ((beta (cycle d) (vecMulVec a H.f) i • W (cycle d) i) *ᵥ z) = 0
  rw [E.last ⟨i,hi⟩,outer_mulVec,dotProduct_smul,zero,smul_zero]

lemma R_independent (p : Fin 21 → K)
    (rel : ∀ t, (∑ i ∈ H.R, p i * (t ⬝ᵥ (V d i *ᵥ A.x))) = 0)
    (i : Fin 21) (hi : i ∈ H.R) : p i = 0 := by
  obtain ⟨z,hz⟩ := H.sizes.2.2 (fun j => p j.val)
  have zero : z.val = 0 := by
    funext k
    have e := H.reduction H.fx z (Pi.single k 1)
    rw [hz,H.gx,mul_one,single_dotProduct,one_mul] at e
    rw [← e]
    exact (sum_coe_sort H.R (fun i => p i * (Pi.single k 1 ⬝ᵥ V d i *ᵥ A.x))).trans (rel _)
  rw [show z = 0 from Subtype.ext zero,map_zero] at hz
  exact (congrFun hz ⟨i,hi⟩).symm

lemma R_gamma (i : Fin 21) (hi : i ∈ H.R) : gamma d i (vecMulVec a H.g) ≠ 0 := by
  let j : H.R := ⟨i,hi⟩
  obtain ⟨z,hz⟩ := H.sizes.2.2 (Pi.single j 1)
  have h : b d H.u i z.val * gamma d i (vecMulVec a H.g) = 1 :=
    (congrFun hz j).trans (Pi.single_eq_same _ _)
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

include H in
lemma old_visible (k : X) : A.u k ⬝ᵥ a ≠ 0 := by
  intro eq
  have skip (i) (hi : i ∈ X) : b d (A.u k) i H.m * gamma d i (vecMulVec a H.g) = 0 := by
    let j : X := ⟨i,hi⟩
    by_cases e : k = j
    · have h := test_X (A := A) a j H.g
      rw [← e,eq,zero_mul] at h
      have zero := (mul_eq_zero.mp h).resolve_left ((H.hs _).mp k.property)
      change _ * gamma d j.val _ = 0
      rw [← e,zero,mul_zero]
    · have h : A.u k ⬝ᵥ A.z j = 0 := (A.dual k j).trans (ite_eq_right e)
      rw [b,A.first ⟨i,hi⟩,outer_mulVec,H.ym,one_smul,h,zero_mul]
  have kill (i) (hi : i ∈ classLabels P x) : b d (A.u k) i H.m = 0 := by
    by_cases mem : i ∈ H.S
    · exact H.S_left eq mem _
    have hr : i ∈ H.R := mem_sdiff.mpr ⟨hi,mem⟩
    refine (mul_eq_zero.mp (H.R_independent
      (fun j => b d (A.u k) j H.m * gamma d j (vecMulVec a H.g)) ?_ i hr)).resolve_right
        (H.R_gamma i hr)
    intro t
    have h := H.cut_sum H.fx _ _ t skip
    rw [eq,mul_zero] at h
    rw [← h]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have h := H.row_expansion (A.u k) H.m (A.z k)
  have one : A.u k ⬝ᵥ A.z k = 1 := (A.dual k k).trans (ite_eq_left rfl)
  rw [H.ym,one,one_mul,sum_eq_zero] at h
  · exact zero_ne_one h
  exact fun i hi => by rw [kill i hi,zero_mul,zero_mul]

lemma old_kernel (k : X) : V d k.val *ᵥ H.w = 0 := by
  have key := test_X (A := A) a k H.g
  rw [H.gx,mul_one] at key
  have hit : gamma d k.val (vecMulVec a H.g) ≠ 0 :=
    right_ne_zero_of_mul (fun h => H.old_visible k (key.symm.trans h))
  funext j
  have e := Internal.pair (C := vecMulVec a H.g) (d := d) (I := univ)
    (fun i hi => (hi (mem_univ _)).elim) (A.u k) H.m (vecMulVec H.w (Pi.single j 1))
  rw [outer_mulVec,outer_mulVec,dotProduct_smul _ _ H.w,H.gw,smul_zero,zero_smul,
    dotProduct_zero,sum_eq_single k.val] at e
  · have one : A.u k ⬝ᵥ A.z k = 1 := (A.dual k k).trans (ite_eq_left rfl)
    rw [b,A.first k,outer_mulVec,H.ym,one_smul,one,one_mul,eval_row,← dotProduct_mulVec,
      single_dotProduct,one_mul] at e
    exact (mul_eq_zero.mp e).resolve_right hit
  · intro i _ ne
    by_cases hi : i ∈ X
    · let r : X := ⟨i,hi⟩
      have hr : k ≠ r := fun he => ne (congrArg Subtype.val he.symm)
      have h : A.u k ⬝ᵥ A.z r = 0 := (A.dual k r).trans (ite_eq_right hr)
      rw [b,A.first ⟨i,hi⟩,outer_mulVec,H.ym,one_smul,h,zero_mul,zero_mul]
    by_cases mem : i ∈ classLabels P x
    · rw [eval_row,← dotProduct_mulVec,H.row_kernel _ mem,dotProduct_zero,mul_zero,zero_mul]
    rw [H.outside H.gw hi mem,mul_zero]
  · exact fun h => (h (mem_univ _)).elim

end Cage

end
end MatrixAlgebras.R017773.RayDimension

