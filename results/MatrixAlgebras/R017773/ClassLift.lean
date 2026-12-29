import MatrixAlgebras.R017773.ClassNine

/-! A row escaping the first row space corresponds to a second-factor
matrix whose value at the other source vector is nonzero. Keep this
matrix together with both disjoint row words. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x : Vec 3 K}
variable {s : Vec 3 K} {P Q : Setup d s}

structure Link (T : Two P Q) where
  D : Mat K
  nz : D *ᵥ Q.v ≠ 0
  v : Vec 3 K
  hv : s ⬝ᵥ v = 0
  z : P.X
  a : Fin 3
  weight : ∀ i : P.J, betaForm d i.val D = z i * point d v i.val a
  left : ∀ i : P.J, P.rows T.left.v i = z i * (T.r ⬝ᵥ point d v i.val)
  right : ∀ i : P.J, P.rows T.right.v i = z i * (T.l ⬝ᵥ point d v i.val)
  al : ∀ i : P.J, T.l ⬝ᵥ point d v i.val = 0 → T.l ⬝ᵥ point d Q.v i.val = 0
  ar : ∀ i : P.J, T.r ⬝ᵥ point d v i.val = 0 → T.r ⬝ᵥ point d Q.v i.val = 0

variable {T : Two P Q}

def Link.flip (H : Link T) : Link T.flip :=
  ⟨H.D,H.nz,H.v,H.hv,H.z,H.a,H.weight,H.right,H.left,H.ar,H.al⟩

abbrev Link.w (H : Link T) := H.D *ᵥ Q.v

lemma Fork.link (L : Fork P Q) (hn : Q.v ∉ K ∙ P.v) :
    ∃ T : Two P Q, Nonempty (Link T) := by
  obtain ⟨x,hx⟩ := L.row_word hn L.left (fun i hi => (L.active i hi).symm)
  obtain ⟨y,hy⟩ := L.row_word hn L.right L.active
  let left : PlaneRow P Q L.l L.r := ⟨x,by rw [hx]; exact L.nz hn L.r L.right L.avoid_r,
    by rw [hx]; exact L.word_support (fun i hi => (L.active i hi).symm),by
      rw [hx]
      intro i hi
      by_contra! miss
      exact (right_ne_zero_of_mul hi) (L.slide_zero (i := i) miss)⟩
  let right : PlaneRow P Q L.r L.l := ⟨y,by rw [hy]; exact L.nz hn L.l L.left L.avoid_l,
    by rw [hy]; exact L.word_support L.active,by
      rw [hy]
      intro i hi
      by_contra! miss
      exact (right_ne_zero_of_mul hi) (L.slide_zero (i := i) miss)⟩
  let T : Two P Q := ⟨L.l,L.r,L.left,L.right,left,right,L.zero⟩
  obtain ⟨a,ha⟩ := L.escapes
  obtain ⟨D,hD⟩ := (L.z.val.1 a).property
  refine ⟨T,⟨D.val,?_,L.R.v,L.R.sv,L.z.val.2,a,fun i => (congrFun hD i).trans
    (L.R.z_apply L.z a i),fun i => congrFun hx i,fun i => congrFun hy i,
      L.avoid_l,L.avoid_r⟩⟩
  intro h
  obtain ⟨u,hu,hu'⟩ := Conductor.dual L.R.nv (independent_move P Q hn L.t L.valid)
  obtain ⟨t,he⟩ := Conductor.lift_shape P.ns L.R.nv (independent_move P Q hn L.t L.valid)
    L.R.sv Q.sv hu hu' D.val D.property
  rw [h,zero_vecMulVec,zero_add] at he
  apply ha
  refine ⟨t,?_⟩
  funext i
  rw [P.row_apply,← he,← hD]
  rfl

lemma projected_eval (P : Setup d s) (u z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (B C : Mat K) :
    ∑ i : P.J, (u ⬝ᵥ point d z i.val) * betaForm d i.val B * gammaForm d i.val C =
      u ⬝ᵥ (C *ᵥ (B *ᵥ z)) := by
  unfold dotProduct
  simp_rw [← P.eval z hz,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Link.flat {u r : Vec 3 K} (H : Link T) (h : ∀ i : P.J, P.rows T.left.v i ≠ 0 →
    gammaForm d i.val (vecMulVec u r) = 0) (hu : T.r ⬝ᵥ u = 1) : r ⬝ᵥ H.w = 0 := by
  have he := projected_eval P T.r Q.v Q.sv H.D (vecMulVec u r)
  rw [sum_eq_zero,Frame.outer_mulVec,dotProduct_smul,hu,smul_eq_mul,mul_one] at he
  · exact he.symm
  intro i _
  by_cases hi : P.rows T.left.v i = 0
  · rw [H.left] at hi
    rw [H.weight]
    rcases mul_eq_zero.mp hi with h | h
    · rw [h,zero_mul,mul_zero,zero_mul]
    · rw [H.ar i h,zero_mul,zero_mul]
  rw [h i hi,mul_zero]

lemma Link.kill (H : Link T) (full : Full P) {a t : Vec 3 K}
    (out : T.r ⬝ᵥ a ≠ 0)
    (here : ∀ i : P.J, gammaForm d i.val (vecMulVec a t) ≠ 0 → i.val ∈ cell P a) :
    t ⬝ᵥ H.w = 0 := by
  let C := vecMulVec a t
  have he := projected_eval P T.r Q.v Q.sv H.D C
  have hc := cancel P T.left.v T.r Q.v Q.sv C
  have eq := congrArg (fun x => (T.r ⬝ᵥ a) * x) he
  rw [mul_sum] at eq
  have replace :
      (∑ i : P.J, (T.r ⬝ᵥ a) *
        ((T.r ⬝ᵥ point d Q.v i.val) * betaForm d i.val H.D * gammaForm d i.val C)) =
      a H.a * ∑ i : P.J, (T.r ⬝ᵥ point d Q.v i.val) * P.rows T.left.v i * gammaForm d i.val C := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : gammaForm d i.val C = 0
    · simp [hi]
    obtain ⟨j,hj,hj',hji⟩ := (cell_iff P _ _).mp (here i hi)
    obtain rfl : j = i := Subtype.ext hji
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed_live P full j hj H.v H.hv)
    rw [H.left,H.weight,← hc,hj',dotProduct_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [replace,hc,mul_zero] at eq
  unfold C at eq
  rw [Frame.outer_mulVec,dotProduct_smul,smul_eq_mul] at eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left out)).resolve_right out

lemma plane_span {l x y u : Vec 3 K} (hl : l ≠ 0)
    (hx : x ≠ 0) (hy : y ∉ K ∙ x) (lx : l ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0)
    (hu : l ⬝ᵥ u = 0) : ∃ a b : K, u = a • x + b • y := by
  obtain ⟨z,hz⟩ := unit hl
  obtain ⟨c,a,b,h⟩ := Internal.basis (show l ⬝ᵥ z ≠ 0 by rw [hz]; exact one_ne_zero)
    lx ly hx hy u
  rw [h] at hu
  have zero : c = 0 := by simpa [dotProduct_add,dotProduct_smul,lx,ly,hz] using hu
  exact ⟨a,b,by rwa [zero,zero_smul,zero_add] at h⟩

variable (A : AtomData d B X) {P Q : Setup d A.y} {T : Two P Q}

lemma Link.in_plane (H : Link T) (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (sep : Separated P) (five : (classLabels P T.left.v).card = 5) :
    ∃ a b : K, H.w = a • A.x + b • T.left.v := by
  obtain ⟨r,hr,rx,rt⟩ := common_kernel (row A.x) (row T.left.v)
  rw [Placement.row_apply,dotProduct_comm] at rx rt
  obtain ⟨u,hu⟩ := unit T.nr
  apply plane_span hr A.x_ne (away A P hs hx T.left.nz) rx rt
  apply H.flat _ hu
  intro i hi
  have mem := five_flat A P hs hx sep T.left.nz five rx rt (mem_union_right X
    ((class_iff _ i).mpr hi))
  change gamma d i.val _ = 0
  rw [gamma_pair]
  simpa only [cycle_U,cycle_V] using (Frame.mem_labels.mp mem) u

end
end MatrixAlgebras.R017773.RayDimension
