import MatrixAlgebras.R017773.ClassPencil

/-! The plane vector gives a full first atom outside the plane.
None of its labels can belong to a nonzero projected row class. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s) (l : Vec 3 K)

lemma rotated_pair (d : SquareAlgorithm K 21) (z l : Vec 3 K) (i : Fin 21) :
    beta (cycle (cycle d)) (vecMulVec z l) i = l ⬝ᵥ point d z i := by
  rw [Frame.eval_row,cycle_V,cycle_W,← dotProduct_mulVec]
  rfl

lemma gamma_pair (d : SquareAlgorithm K 21) (u v : Vec 3 K) (i : Fin 21) :
    gamma d i (vecMulVec u v) = v ⬝ᵥ (W d i *ᵥ u) := by
  simp only [gamma,vecMulVec_apply,dotProduct,mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma outer_triple_with_vector (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0)
    (big : 7 ≤ Module.finrank K (observed P Q l).range)
    (small : (outer P Q l).card ≤ 8) :
    ∃ I ⊆ outer P Q l, I.card = 3 ∧ (∀ i ∈ I, s ᵥ* V d i = 0) ∧
      ∃ z : Vec 3 K, z ≠ 0 ∧ s ⬝ᵥ z = 0 ∧ ∀ i ∉ I, l ⬝ᵥ point d z i = 0 := by
  classical
  obtain ⟨z,hz,hs,h⟩ := plane_vector P Q l hn big small
  let I := univ.filter fun i => l ⬝ᵥ point d z i ≠ 0
  have mem (i) : i ∈ I ↔ l ⬝ᵥ point d z i ≠ 0 := by simp [I]
  have sub : I ⊆ outer P Q l := fun i hi => by_contra fun ho =>
    (mem _).mp hi (off P Q l hn ho hs)
  have supp : IsSupport (cycle (cycle d)) (vecMulVec z l) I := by
    intro i
    rw [rotated_pair]
    exact mem _
  have nz : vecMulVec z l ≠ 0 := by
    obtain ⟨a,ha⟩ := nonzero_coord hz
    obtain ⟨b,hb⟩ := nonzero_coord hl
    exact fun he => mul_ne_zero ha hb (congrArg (fun M : Mat K => M a b) he)
  have low := slice_weight _ _ _ supp nz
  have high := Line.capacity (cycle d) le_rfl l hl I (by
    intro i hi u hu
    rw [cycle_V]
    funext b
    let v : Vec 3 K := Pi.single b 1
    have hc : l ᵥ* vecMulVec u v = 0 := by
      rw [vecMul_vecMulVec,hu,zero_smul]
    have he := (mul_eq_zero.mp (h _ hc ⟨i,sub hi⟩)).resolve_left ((mem i).mp hi)
    simpa [gamma_pair,v,single_dotProduct] using he)
  have size := Nat.le_antisymm high low
  obtain ⟨T⟩ := atom_of_weight _ _ _ supp size
  have sy : s ⬝ᵥ T.x = 0 := by
    have he := congrArg (fun M : Mat K => s ᵥ* M) T.test
    rw [vecMul_vecMulVec,vecMul_vecMulVec,hs,zero_smul] at he
    exact (smul_eq_zero.mp he.symm).resolve_right T.y_ne
  refine ⟨I,sub,size,fun i hi => ?_,z,hz,hs,fun i hi =>
    not_ne_iff.mp (mt (mem i).mpr hi)⟩
  have he := congrArg (fun M : Mat K => s ᵥ* M) (T.last ⟨i,hi⟩)
  simp only [cycle_W,cycle_U,vecMul_smul,vecMul_vecMulVec,sy,zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left ((supp i).mp hi)

lemma outer_triple (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0)
    (big : 7 ≤ Module.finrank K (observed P Q l).range)
    (small : (outer P Q l).card ≤ 8) :
    ∃ I ⊆ outer P Q l, I.card = 3 ∧ ∀ i ∈ I, s ᵥ* V d i = 0 := by
  obtain ⟨I,hI,hc,h,_⟩ := outer_triple_with_vector P Q l hn hl big small
  exact ⟨I,hI,hc,h⟩

lemma nine (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0) (full : Full P) {r : Vec 3 K}
    (t : PlaneRow P Q r l) (large : 6 ≤ (classLabels P t.v).card) :
    (inLabels P Q l).card ≤ 9 := by
  classical
  by_contra! many
  have sub := class_exterior P Q l t
  have ho : inLabels P Q l ⊆ P.J := filter_subset _ _
  have small : (outer P Q l).card ≤ 8 := by
    rw [outer,card_sdiff_of_subset ho,full.labels]
    omega
  obtain ⟨i,hi⟩ := Function.ne_iff.mp t.nz
  have hc := (class_iff _ i).mpr hi
  rw [P.row_apply] at hi
  have big := seven_observed P Q l hn hl (x := t.v) ⟨i.val,sub hc,hi⟩
  obtain ⟨I,hI,size,hz⟩ := outer_triple P Q l hn hl big small
  have hd : Disjoint I (classLabels P t.v) := by
    apply disjoint_left.mpr
    intro j hj hj'
    have nz := (class_iff _ (⟨j,class_sub _ hj'⟩ : P.J)).mp hj'
    apply nz
    change (s ᵥ* V d j) ⬝ᵥ t.v = 0
    rw [hz _ hj,zero_dotProduct]
  have le := card_le_card (union_subset hI sub)
  rw [card_union_of_disjoint hd] at le
  omega

end
end MatrixAlgebras.R017773.RayDimension
