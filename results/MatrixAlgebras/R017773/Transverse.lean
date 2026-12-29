import MatrixAlgebras.R017773.RowCollapse
import MatrixAlgebras.R017773.PlaneChange

/-! For eight plane labels the outside evaluations split by projected
row direction. A dual coordinate is supported on just one direction,
which is also its row direction. -/
namespace MatrixAlgebras.R017773.Transverse
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.Few
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {l w : Vec 3 K} {I : Support 21}

lemma budget (hl : l ≠ 0) (size : (outside d l).card = 13) : Budget d l := by
  obtain ⟨S,n,h⟩ := Sections.two le_rfl d l hl
  exact ⟨S,by omega,h⟩

variable (E : Evaluations d l) {i k : Fin 21} {A : Mat K}

lemma same (hl : l ≠ 0) (size : (outside d l).card = 13)
    (hi : i ∈ outside d l) (_hk : k ∈ E.Z)
    (away : ∀ j ∈ E.Z, j ≠ k → beta d A j = 0)
    (hit : beta d A i ≠ 0) (z : Vec 3 K) :
    b d l k z = 0 ↔ b d l i z = 0 := by
  classical
  obtain ⟨B,hb⟩ := External.split hl (budget hl size) A z
  constructor
  · intro zero
    have hz : B = 0 := by
      apply E.map.injective
      rw [map_zero]
      funext j
      rw [E.apply,hb _ (E.sub j.property)]
      by_cases h : j.val = k
      · rw [h,ite_eq_left zero]; rfl
      · rw [away _ j.property h,ite_self]; rfl
    by_contra h
    have he := hb i hi
    rw [ite_eq_right h,hz] at he
    exact hit (he.symm.trans (map_zero (betaForm d i)))
  · intro zero
    by_contra h
    have hz : B = A := by
      apply E.map.injective
      funext j
      rw [E.apply,E.apply,hb _ (E.sub j.property)]
      by_cases e : j.val = k
      · rw [e,ite_eq_right h]
      · rw [away _ j.property e,ite_self]
    exact hit (by simpa [hz,zero] using hb i hi)

lemma kills (hl : l ≠ 0) (size : (outside d l).card = 13)
    (hi : i ∈ outside d l) (hk : k ∈ E.Z)
    (away : ∀ j ∈ E.Z, j ≠ k → beta d A j = 0)
    (hit : beta d A i ≠ 0) {z : Vec 3 K}
    (hz : b d l i z = 0) : A *ᵥ z = 0 := by
  have eq := (same E hl size hi hk away hit z).mpr hz
  obtain ⟨v,hv⟩ := Joint.normalize hl
  funext j
  have h := evaluated d l z A (vecMulVec v (Pi.single j 1))
  rw [sum_eq_zero,vecMul_vecMulVec,dotProduct_comm l v,hv,one_smul] at h
  · simpa [Pi.single_apply] using h.symm
  intro m hm
  by_cases e : beta d A m = 0
  · rw [e,mul_zero,zero_mul]
  rw [(same E hl size hm hk away e z).mp eq,zero_mul,zero_mul]

lemma transpose_beta (D : SquareAlgorithm K 21) (A : Mat K) (i : Fin 21) :
    beta (flip D) Aᵀ i = beta D A i := by
  have h : V (flip D) i = (V D i)ᵀ := by
    ext a b
    simp [V,Few.flip,Tensor.rowMajorTranspose]
  simp only [beta,h,transpose_apply]
  rw [sum_comm]

def mirror (e : outside d l = outside (flip d) w) : Evaluations (flip d) w where
  Z := E.Z
  sub := e ▸ E.sub
  size := E.size
  map := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).trans E.map
  apply A i := by
    change E.map Aᵀ i = _
    rw [E.apply,← transpose_beta d Aᵀ,transpose_transpose]

lemma lines (hl : l ≠ 0) (size : (outside d l).card = 13)
    (hi : i ∈ outside d l) (hk : k ∈ E.Z)
    (away : ∀ j ∈ E.Z, j ≠ k → beta d A j = 0)
    (hit : beta d A i ≠ 0) (e : outside d l = outside (flip d) w) (hw : w ≠ 0) :
    A ∈ K ∙ vecMulVec (w ᵥ* U (flip d) i) (l ᵥ* U d i) := by
  let b1 := l ᵥ* U d i
  let b2 := w ᵥ* U (flip d) i
  have nb1 : b1 ≠ 0 := by
    obtain ⟨z,hz⟩ := (mem_outside d).mp hi
    exact fun h => hz (by unfold b1 at h; rw [b,dotProduct_mulVec,h,zero_dotProduct])
  have nb2 : b2 ≠ 0 := by
    obtain ⟨z,hz⟩ := (mem_outside _).mp (e ▸ hi : i ∈ outside (flip d) w)
    exact fun h => hz (by unfold b2 at h; rw [b,dotProduct_mulVec,h,zero_dotProduct])
  obtain ⟨v,hv⟩ := Joint.normalize nb1
  have col : A *ᵥ v ∈ K ∙ b2 := by
    apply Extras.vector_in_line nb2
    intro z hz
    have h := kills (mirror E e) hw (by rw [← e,size]) (e ▸ hi) hk
      (A := Aᵀ) (by intro j hj ne; rw [transpose_beta]; exact away _ hj ne)
      (by rwa [transpose_beta]) (z := z) (by rw [b,dotProduct_mulVec,dotProduct_comm,hz])
    rw [dotProduct_mulVec,← mulVec_transpose,h,zero_dotProduct]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp col
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  let t : Vec 3 K := Pi.single j 1
  have h := kills E hl size hi hk away hit (z := t - (b1 ⬝ᵥ t) • v) (by
    rw [b,dotProduct_mulVec]
    change b1 ⬝ᵥ _ = _
    rw [dotProduct_sub,dotProduct_smul,dotProduct_comm b1 v,hv,smul_eq_mul,mul_one,sub_self])
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at h
  rw [smul_mulVec,outer_mulVec,smul_comm,hc]
  exact h.symm

end
end MatrixAlgebras.R017773.Transverse

