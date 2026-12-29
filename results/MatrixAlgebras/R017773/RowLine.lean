import MatrixAlgebras.R017773.RowCount

/-! If all restricted matrices in a row class have image on one line,
there are exactly five. The evaluations of the third factors on that
line, outside the class and the original atom, span a single line. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x a : Vec 3 K}

private lemma count_out {O H : Support 21}
    (e : O = P.J \ classLabels P x) (gone : ∀ i ∈ classLabels P x, Gone d A.y a i)
    (sub : H ⊆ O) (big : H.card + 9 ≤ O.card) (N : EraseC d a H) :
    12 + H.card ≤ O.card := by
  obtain ⟨j,hj,⟨M⟩⟩ := pivotB d A.y_ne (G := O \ H) (by rw [card_sdiff_of_subset sub]; omega)
  have bound := lower_bound (L := (O \ H).erase j) M N (Rect.eleven K) (by
    intro i hi
    by_cases eq : i = j
    · exact Or.inr (Or.inl (mem_singleton.mpr eq))
    by_cases mem : i ∈ H
    · exact Or.inr (Or.inr mem)
    left
    by_cases inside : i ∈ classLabels P x
    · exact gone i inside
    have out : i ∉ P.J := fun h => hi (mem_erase.mpr ⟨eq,mem_sdiff.mpr
      ⟨by rw [e]; exact mem_sdiff.mpr ⟨h,inside⟩,mem⟩⟩)
    intro z hz
    exact show point d z i ∈ K ∙ a by rw [P.zero _ out _ hz]; exact Submodule.zero_mem _)
  rw [card_erase_of_mem hj,card_sdiff_of_subset sub] at bound
  omega

lemma cost_line (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (nz : P.rows x ≠ 0) (ha : a ≠ 0)
    (gone : ∀ i ∈ classLabels P x, Gone d A.y a i) :
    (classLabels P x).card = 5 ∧
      ∃ w : Vec 3 K, w ≠ 0 ∧ ∀ i ∈ P.J \ classLabels P x, W d i *ᵥ a ∈ K ∙ w := by
  let O := P.J \ classLabels P x
  have hj : P.J.card = 18 := by
    rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple _ _ _ hx]
  let idB : EraseB d A.y ∅ := ⟨LinearMap.id,fun _ _ _ => rfl,fun _ i hi => (notMem_empty i hi).elim⟩
  let idC : EraseC d a ∅ := ⟨LinearMap.id,fun _ _ _ => rfl,fun _ i hi => (notMem_empty i hi).elim⟩
  have lb : 11 ≤ O.card := by
    apply lower_bound idB idC (Rect.eleven K)
    intro i hi
    left
    by_cases h : i ∈ classLabels P x
    · exact gone _ h
    intro z hz
    exact show point d z i ∈ K ∙ a by
      rw [P.zero i (fun hh => hi (mem_sdiff.mpr ⟨hh,h⟩)) _ hz]
      exact Submodule.zero_mem _
  obtain ⟨i,hi,z,hz⟩ := exists_pivot d ha (O := O) (by omega)
  obtain ⟨N⟩ := erase_one hz
  have lo := count_out A P (O := O) rfl gone (singleton_subset_iff.mpr hi)
    (by rw [card_singleton]; omega) N
  rw [card_singleton] at lo
  have high : O.card ≤ 13 := by
    have := at_least_five A P hs hx nz
    rw [show O = _ from rfl,card_sdiff_of_subset (class_sub _),hj]
    omega
  have w : W d i *ᵥ a ≠ 0 := fun h => hz (by rw [read_gamma,h,zero_dotProduct])
  refine ⟨?_,_,w,fun j hj => ?_⟩
  · have := at_least_five A P hs hx nz
    change 12 + 1 ≤ (P.J \ classLabels P x).card at lo
    rw [card_sdiff_of_subset (class_sub _),hj] at lo
    omega
  by_contra hn
  obtain ⟨r,ri,rj⟩ := Conductor.dual w hn
  have ne : i ≠ j := fun h => zero_ne_one (ri.symm.trans (by rwa [h]))
  obtain ⟨N'⟩ := erase_two N (j := j) (r := r)
    (by rw [read_gamma,dotProduct_comm,ri]) (by rw [read_gamma,dotProduct_comm,rj]; exact one_ne_zero)
  have sub : {i,j} ⊆ O := insert_subset hi (singleton_subset_iff.mpr hj)
  have h := count_out A P (O := O) rfl gone sub (by rw [card_pair ne]; omega) N'
  rw [card_pair ne] at h
  omega

lemma flat_row (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (nz : P.rows x ≠ 0) (five : (classLabels P x).card = 5) {r : Vec 3 K}
    (rx : r ⬝ᵥ A.x = 0) (rt : r ⬝ᵥ x = 0) :
    X ∪ classLabels P x ⊆ Frame.labels (cycle (cycle d)) r := by
  intro i hi
  apply Frame.mem_labels.mpr
  intro z
  rw [cycle_U,cycle_V]
  rcases mem_union.mp hi with ix | it
  · have he := A.last ⟨i,ix⟩
    apply mul_left_cancel₀ ((hs i).mp ix)
    rw [mul_zero,← smul_eq_mul,← dotProduct_smul,← smul_mulVec]
    rw [show beta d B i • W d i = _ from he,Frame.outer_mulVec,dotProduct_smul,rx,smul_zero]
  have hz : classCode P x (vecMulVec z r) = 0 := by
    by_contra h
    have h₁ := four_of_probe A P hs hx nz rx rt h
    have h₂ := unrestricted_cost A P hs hx nz
    omega
  rw [← gamma_pair]
  exact congrFun hz ⟨i,it⟩


lemma disjoint_row (hx : X ∈ parts d 1) (x : Vec 3 K) : Disjoint X (classLabels P x) := by
  apply disjoint_left.mpr
  intro i hi hj
  have he := class_sub _ hj
  rw [complement A P hx] at he
  exact mem_compl.mp he hi

lemma row_forms (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (nz : P.rows x ≠ 0) (ha : a ≠ 0) (five : (classLabels P x).card = 5)
    {w : Vec 3 K} (nw : w ≠ 0)
    (out : ∀ i ∈ P.J \ classLabels P x, W d i *ᵥ a ∈ K ∙ w) :
    (∃ f : Vec 3 K, f ⬝ᵥ w = 0 ∧ f ⬝ᵥ A.x = 0 ∧ f ⬝ᵥ x = 1) ∧
    ∃ g : Vec 3 K, g ⬝ᵥ w = 0 ∧ g ⬝ᵥ A.x = 1 := by
  have no (r : Vec 3 K) (hr : r ≠ 0) (rw' : r ⬝ᵥ w = 0)
      (rx : r ⬝ᵥ A.x = 0) (rt : r ⬝ᵥ x = 0) : False := by
    have all (i : Fin 21) : gamma d i (vecMulVec a r) = 0 := by
      rw [gamma_pair]
      by_cases hi : i ∈ X ∪ classLabels P x
      · exact Frame.mem_labels.mp (flat_row A P hs hx nz five rx rt hi) a
      have hj : i ∈ P.J \ classLabels P x := by
        rw [complement A P hx]
        simp only [mem_sdiff,mem_compl]
        exact not_or.mp (mt mem_union.mpr hi)
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (out i hj)
      rw [← hc,dotProduct_smul,rw',smul_zero]
    obtain ⟨u,ua⟩ := Joint.normalize ha
    obtain ⟨v,vr⟩ := Joint.normalize hr
    have h := Internal.pair (C := vecMulVec a r) (d := d) (I := univ)
      (fun i hi => (hi (mem_univ _)).elim) u (Pi.single 0 1) (vecMulVec v (Pi.single 0 1))
    rw [sum_eq_zero,Frame.outer_mulVec,Frame.outer_mulVec,single_dotProduct,Pi.single_eq_same,
      mul_one,one_smul,dotProduct_comm r v,vr,one_smul,ua] at h
    · exact zero_ne_one h
    · exact fun i _ => by rw [all,mul_zero]
  constructor
  · obtain ⟨f,hf,fw,fx⟩ := common_kernel (row w) (row A.x)
    rw [Placement.row_apply,dotProduct_comm] at fw fx
    refine ⟨(f ⬝ᵥ x)⁻¹ • f,?_,?_,?_⟩
    · rw [smul_dotProduct,fw,smul_zero]
    · rw [smul_dotProduct,fx,smul_zero]
    · rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ (fun h => no f hf fw fx h)]
  apply Conductor.dual nw
  intro e
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
  obtain ⟨f,hf,fw,ft⟩ := common_kernel (row w) (row x)
  rw [Placement.row_apply,dotProduct_comm] at fw ft
  exact no f hf fw (by rw [← hc,dotProduct_smul,fw,smul_zero]) ft

end
end MatrixAlgebras.R017773.RayDimension

