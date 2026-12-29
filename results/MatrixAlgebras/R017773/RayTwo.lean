import MatrixAlgebras.R017773.RaySigns

/-! Each row class meets two different stationary columns, each
supported on at least three labels. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {P Q : Setup d s} {l r : Vec 3 K}

lemma cancel (P : Setup d s) (x u z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (C : Mat K) :
    ∑ i : P.J, (u ⬝ᵥ point d z i.val) * P.rows x i * gammaForm d i.val C = 0 := by
  let B := vecMulVec x s
  have e : (∑ i : P.J, (u ⬝ᵥ point d z i.val) * P.rows x i * gammaForm d i.val C) =
      ∑ a, u a * ∑ i : P.J, point d z i.val a * betaForm d i.val B * gammaForm d i.val C := by
    simp only [dotProduct,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    rw [P.row_apply]
    change _ * betaForm d i.val B * _ = _
    ring
  rw [e]
  simp_rw [P.eval z hz]
  unfold B
  simp only [Frame.outer_mulVec,hz,zero_smul,mulVec_zero,Pi.zero_apply,mul_zero,sum_const_zero]

lemma witness_live (sep : Separated P)
    (hi : LinearIndependent K (fun i : rest P => W d i.val))
    (x : Vec 3 K) (hx : P.rows x ≠ 0) {a : Vec 3 K} (ha : a ≠ 0) :
    ∃ i ∈ live P, P.rows x i ≠ 0 ∧ direction P i ≠ a := by
  by_contra! miss
  obtain ⟨i,nz,out⟩ := sep x hx a ha
  apply out
  apply Extras.vector_in_line ha
  intro u hu
  let f : P.X := fun j => (u ⬝ᵥ point d P.v j.val) * P.rows x j
  have hv (j) (hj : j ∈ live P) : f j = 0 := by
    by_cases h : P.rows x j = 0
    · simp [f,h]
    unfold f
    rw [← normalized P j,miss _ hj h,dotProduct_smul,hu,smul_zero,zero_mul]
  exact (mul_eq_zero.mp (vanish_outside P hi f hv (cancel P x u P.v P.sv) i)).resolve_right nz

lemma twice (sep : Separated P)
    (hi : LinearIndependent K (fun i : rest P => W d i.val))
    (x : Vec 3 K) (hx : P.rows x ≠ 0) :
    ∃ i ∈ live P, ∃ j ∈ live P, P.rows x i ≠ 0 ∧ P.rows x j ≠ 0 ∧
      direction P i ≠ direction P j := by
  obtain ⟨j,hj,hj',_⟩ := witness_live sep hi x hx P.nv
  obtain ⟨i,h,h',ne⟩ := witness_live sep hi x hx (direction_ne P j)
  exact ⟨i,h,j,hj,h',hj',ne⟩

lemma forbidden {i : P.J} (t : PlaneRow P Q l r)
    (full : Full P) (hi : i ∈ live P) (nz : P.rows t.v i ≠ 0) :
    l ⬝ᵥ direction P i = 0 ∧ r ⬝ᵥ direction P i ≠ 0 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed_live P full i hi Q.v Q.sv)
  have z := (t.plane i nz).1
  rw [← normalized P i,dotProduct_smul,smul_eq_mul] at z
  refine ⟨(mul_eq_zero.mp z).resolve_left (P.generic _ i.property),?_⟩
  intro h
  have ho := t.outside i nz
  rw [← hc,← normalized P i,dotProduct_smul,dotProduct_smul,h,smul_zero,smul_zero] at ho
  exact ho.elim (fun h => h rfl) (fun h => h rfl)

def classLabels (P : Setup d s) (x : Vec 3 K) : Support 21 := by
  classical
  exact P.J.filter fun i => beta d (vecMulVec x s) i ≠ 0

def inLabels (P Q : Setup d s) (l : Vec 3 K) : Support 21 := by
  classical
  exact P.J.filter fun i => InPlane l (point d P.v i) (point d Q.v i)

lemma class_iff (x : Vec 3 K) (i : P.J) :
    i.val ∈ classLabels P x ↔ P.rows x i ≠ 0 := by
  classical
  simp [classLabels,P.row_apply,i.property]

lemma class_sub (x : Vec 3 K) : classLabels P x ⊆ P.J := by
  classical
  exact filter_subset _ _

lemma in_iff (i : P.J) :
    i.val ∈ inLabels P Q l ↔ InPlane l (point d P.v i.val) (point d Q.v i.val) := by
  classical
  simp [inLabels,i.property]

lemma PlaneRow.sub (g : PlaneRow P Q l r) :
    classLabels P g.v ⊆ inLabels P Q l := by
  intro i hi
  let j : P.J := ⟨i,class_sub _ hi⟩
  exact (in_iff j).mpr (g.plane j ((class_iff _ j).mp hi))

lemma cell_plane {a : Vec 3 K} (full : Full P) (ha : l ⬝ᵥ a = 0) :
    cell P a ⊆ inLabels P Q l := by
  intro i hi
  obtain ⟨j,hj,rfl,rfl⟩ := (cell_iff P _ _).mp hi
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed_live P full _ hj Q.v Q.sv)
  apply (in_iff j).mpr
  unfold InPlane
  rw [← hc,← normalized P j,dotProduct_smul,dotProduct_smul,ha,smul_zero,smul_zero]
  exact ⟨rfl,rfl⟩

lemma live_big {X : Support 21} {B : Mat K} (A : AtomData d B X)
    (P : Setup d A.y) (hx : X ∈ parts d 1) (full : Full P) (x : Vec 3 K)
    (i : P.J) (hi : i ∈ live P) (hit : P.rows x i ≠ 0) :
    3 ≤ (cell P (direction P i)).card := by
  have hg := mem_image_of_mem (cell P) ((rays_iff P _).mpr ⟨i,hi,rfl⟩)
  obtain ⟨hn,a,t,T⟩ := ShortTotal.slices A P hx full hg
  have lb := StationaryRows.budget A T hn
  by_contra! small
  have hz := StationaryRows.pair A T (by omega) i.val ((cell_iff P _ _).mpr ⟨i,hi,rfl,rfl⟩)
  apply hit
  change (A.y ᵥ* V d i.val) ⬝ᵥ x = 0
  rw [hz,zero_dotProduct]

end
end MatrixAlgebras.R017773.RayDimension
