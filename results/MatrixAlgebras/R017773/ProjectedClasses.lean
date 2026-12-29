import MatrixAlgebras.R017773.ProjectedStationary

/-! Rank-one tests from coordinate classes of a stationary first conductor. -/
namespace MatrixAlgebras.R017773.ProjectedStationary
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Line
noncomputable section

variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

lemma masked_closed (full : Closed P) (w : ↥(values P).range) (i : P.J) :
    ∃ y : ↥(values P).range, (∀ j, direction P j = direction P i → y.val j = w.val j) ∧
      ∀ j, direction P j ≠ direction P i → y.val j = 0 := by
  classical
  suffices ∀ S : Finset ↥P.J, ∃ y : ↥(values P).range,
      (∀ j, direction P j = direction P i → y.val j = w.val j) ∧
      ∀ j ∈ S, direction P j ≠ direction P i → y.val j = 0 by
    obtain ⟨y,hy,hz⟩ := this univ
    exact ⟨y,hy,fun j => hz j (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨w,fun _ _ => rfl,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨y,hy,hz⟩ := ih
    by_cases h : direction P j = direction P i
    · refine ⟨y,hy,fun k hk hn => ?_⟩
      exact hz _ ((mem_insert.mp hk).resolve_left (fun e => hn (e ▸ h))) hn
    obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    let l := (Pi.single a (1 : K)) - (direction P j a) • P.u
    have entry (k : P.J) : l ⬝ᵥ direction P k = direction P k a - direction P j a := by
      rw [show l = _ from rfl,sub_dotProduct,single_dotProduct,one_mul,smul_dotProduct,norm,
        smul_eq_mul,mul_one]
    let b := (direction P i a - direction P j a)⁻¹
    refine ⟨⟨_,multiply_closed P full (b • l) y.property⟩,?_,?_⟩
    · intro k hk
      change ((b • l) ⬝ᵥ direction P k) * y.val k = _
      rw [smul_dotProduct,smul_eq_mul,entry,hy k hk,hk]
      unfold b
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ha)),one_mul]
    · intro k hk hn
      change ((b • l) ⬝ᵥ direction P k) * y.val k = _
      rcases mem_insert.mp hk with rfl | hk
      · rw [smul_dotProduct,entry,sub_self,smul_zero,zero_mul]
      rw [hz _ hk hn,mul_zero]

lemma masked (full : Full P) (w : ↥(values P).range) (i : P.J) :
    ∃ y : ↥(values P).range, (∀ j, direction P j = direction P i → y.val j = w.val j) ∧
      ∀ j, direction P j ≠ direction P i → y.val j = 0 :=
  masked_closed P (closure P full) w i

def Seen (a : Vec 3 K) (C : Mat K) : Prop :=
  ∀ i : P.J, gammaForm d i.val C ≠ 0 → direction P i = a

lemma normalized (i : P.J) :
    (P.u ⬝ᵥ point d P.v i.val) • direction P i = point d P.v i.val :=
  smul_inv_smul₀ (P.generic _ i.property) _

lemma shape {C : Mat K} {a : Vec 3 K} (ha : a ≠ 0) (hc : Seen P a C) :
    ∃ t, C = vecMulVec a t := by
  have each (e : Fin 3) : C *ᵥ Pi.single e 1 ∈ K ∙ a := by
    apply Extras.vector_in_line ha
    intro l hl
    obtain ⟨j,hj⟩ := nonzero_coord P.nv
    let B := vecMulVec (Pi.single e (1 : K)) (Pi.single j 1)
    have he := P.dot_eval l B C
    rw [sum_eq_zero] at he
    · unfold B at he
      rw [Frame.outer_mulVec,single_dotProduct,one_mul,mulVec_smul,dotProduct_smul,smul_eq_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hj
    intro i hi
    by_cases h : gammaForm d i C = 0
    · rw [h,mul_zero]
    have hd := normalized P ⟨i,hi⟩
    rw [hc ⟨i,hi⟩ h] at hd
    change (P.u ⬝ᵥ point d P.v i) • a = point d P.v i at hd
    rw [← hd,dotProduct_smul,hl,smul_zero,zero_mul,zero_mul]
  choose t ht using fun e => Submodule.mem_span_singleton.mp (each e)
  refine ⟨t,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro e
  rw [Frame.outer_mulVec,dotProduct_single_one,ht]


lemma complete (h : Full P) : P.n.range = P.H.dualAnnihilator := by
  have le : P.n.range ≤ P.H.dualAnnihilator := by
    rintro _ ⟨C,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨f,rfl⟩
    change (∑ i : P.J, (∑ a, point d P.v i.val a * (f a).val i) * gammaForm d i.val C) = 0
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun a _ => P.shortCancel a (f a) C
  apply Submodule.eq_of_le_of_finrank_le le
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq P.H
  rw [show Module.finrank K P.X = P.J.card by simp [Setup.X],
    (dims P h).2.2,h.labels] at he
  rw [LinearMap.finrank_range_of_inj P.n_inj,
    show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]]
  omega

lemma independent (h : Full P) (f : P.X)
    (zero : ∀ a : Fin 3, ∀ B : Mat K,
      ∑ i : P.J, point d P.v i.val a * betaForm d i.val B * f i = 0) : f = 0 := by
  let m : Module.Dual K P.X :=
    {toFun := fun w => ∑ i : P.J, w i * f i
     map_add' := by intros; simp [add_mul,sum_add_distrib]
     map_smul' := by intros; simp [mul_sum,mul_assoc]}
  have hm : m ∈ P.n.range := by
    rw [complete P h]
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨b,rfl⟩
    change (∑ i : P.J, (∑ a, point d P.v i.val a * (b a).val i) * f i) = 0
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    obtain ⟨L,hL⟩ := (b a).property
    rw [← hL]
    exact zero a L.val
  obtain ⟨C,hC⟩ := hm
  have eq (i : P.J) : gammaForm d i.val C = f i := by
    have he := congrArg (fun l : Module.Dual K P.X => l (Pi.single i 1)) hC
    change (∑ j : P.J, (Pi.single i 1 : P.X) j * gammaForm d j.val C) =
        ∑ j : P.J, (Pi.single i 1 : P.X) j * f j at he
    simpa [Pi.single_apply] using he
  obtain ⟨j,hj⟩ := nonzero_coord P.nv
  have h0 : C = 0 := by
    ext a e
    let B := vecMulVec (Pi.single e (1 : K)) (Pi.single j 1)
    have he := P.eval P.v P.sv a B C
    simp_rw [eq] at he
    unfold B at he
    rw [zero,Frame.outer_mulVec,single_dotProduct,one_mul,mulVec_smul,Pi.smul_apply,
      smul_eq_mul,mulVec_single] at he
    simpa using (mul_eq_zero.mp he.symm).resolve_left hj
  funext i
  rw [← eq,h0,map_zero]
  rfl

lemma fixed (h : Full P) {a t : Vec 3 K} (ha : a ≠ 0) (hc : Seen P a (vecMulVec a t))
    (i : P.J) (hi : gammaForm d i.val (vecMulVec a t) ≠ 0) (z : Vec 3 K)
    (hz : s ⬝ᵥ z = 0) : point d z i.val ∈ K ∙ a := by
  apply Extras.vector_in_line ha
  intro l hl
  let C := vecMulVec a t
  let f : P.X := fun j => ((l ⬝ᵥ point d z j.val) * gammaForm d j.val C) /
    (P.u ⬝ᵥ point d P.v j.val)
  have eq (j : P.J) (k : Fin 3) (B : Mat K) :
      point d P.v j.val k * betaForm d j.val B * f j =
        a k * ((l ⬝ᵥ point d z j.val) * betaForm d j.val B * gammaForm d j.val C) := by
    by_cases hj : gammaForm d j.val C = 0
    · simp [f,hj]
    have hd := congrFun (normalized P j) k
    rw [hc j hj,Pi.smul_apply,smul_eq_mul] at hd
    unfold f
    rw [← hd]
    field_simp [P.generic j.val j.property]
  have hf : f = 0 := by
    apply independent P h
    intro k B
    simp_rw [fun j => eq j k B]
    rw [← mul_sum,sum_coe_sort P.J (fun j => (l ⬝ᵥ point d z j) *
      betaForm d j B * gammaForm d j C)]
    have he := Internal.pair (d := d) (I := univ) (C := C)
      (fun j hj => (hj (mem_univ _)).elim) l z B
    rw [sum_subset (subset_univ _) (fun j _ hj => ?_)]
    · change a k * (∑ j, b d l j z * beta d B j * gamma d j C) = 0
      rw [he,Frame.outer_mulVec,dotProduct_smul,hl,smul_zero,mul_zero]
    rw [P.zero _ hj z hz,dotProduct_zero,zero_mul,zero_mul]
  have hz' : (l ⬝ᵥ point d z i.val) * gammaForm d i.val C = 0 :=
    (div_eq_zero_iff.mp (show f i = 0 from congrFun hf i)).resolve_right (P.generic _ i.property)
  exact (mul_eq_zero.mp hz').resolve_right hi

end
end MatrixAlgebras.R017773.ProjectedStationary

