import MatrixAlgebras.R017773.RaySplit

/-! If the conductor is supported on two planes then the restricted row
code admits a basis of disjoint supports, one on each plane. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {P Q : Setup d s}

namespace Fork
variable (L : Fork P Q)

abbrev R := move P Q L.t L.valid

def word (l : Vec 3 K) : P.X :=
  fun i => L.z.val.2 i * (l ⬝ᵥ point d L.R.v i.val)

lemma in_range (l : Vec 3 K) : L.word l ∈ L.R.B := by
  have he : L.word l = ∑ a, l a • (L.z.val.1 a).val := by
    funext i
    change _ = (∑ a, l a • (L.z.val.1 a).val) (⟨i.val,i.property⟩ : L.R.J)
    rw [Finset.sum_apply]
    simp only [word,Pi.smul_apply,smul_eq_mul,L.R.z_apply,dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (L.z.val.1 a).property

lemma nz (hn : Q.v ∉ K ∙ P.v) (l : Vec 3 K) (hl : l ≠ 0) (ha : Avoid P Q l L.t) :
    L.word l ≠ 0 := by
  intro he
  apply no_plane L.R Q L.z (independent_move P Q hn L.t L.valid) L.escapes l hl
  intro i hi a
  have hz : l ⬝ᵥ point d L.R.v i.val = 0 :=
    (mul_eq_zero.mp (congrFun he i)).resolve_left hi
  rw [ha i hz,hz,zero_mul,zero_mul]

lemma slide_zero {i : P.J} {l : Vec 3 K}
    (h : InPlane l (point d P.v i.val) (point d Q.v i.val)) :
    l ⬝ᵥ point d L.R.v i.val = 0 := by
  change l ⬝ᵥ point d (path P Q L.t) i.val = 0
  rw [eq_path,dotProduct_add,dotProduct_smul,h.1,h.2,smul_zero,add_zero]

lemma word_support {l r : Vec 3 K} (cover : ∀ i : P.J, L.z.val.2 i ≠ 0 →
      SplitPlanes l r (point d P.v i.val) (point d Q.v i.val))
    (i : P.J) (hi : L.word l i ≠ 0) :
    InPlane r (point d P.v i.val) (point d Q.v i.val) := by
  exact (cover i (left_ne_zero_of_mul hi)).resolve_left
    (fun h => (right_ne_zero_of_mul hi) (L.slide_zero (i := i) h))

lemma row_word (hn : Q.v ∉ K ∙ P.v) {l r : Vec 3 K} (hr : r ≠ 0)
    (cover : ∀ i : P.J, L.z.val.2 i ≠ 0 →
      SplitPlanes l r (point d P.v i.val) (point d Q.v i.val)) :
    ∃ x, P.rows x = L.word l := by
  obtain ⟨B,hB⟩ := in_range L l
  obtain ⟨w,hw⟩ := unit hr
  have hz : B.val *ᵥ Q.v = 0 := by
    funext e
    let C := vecMulVec w (Pi.single e (1 : K))
    have he : r ⬝ᵥ (C *ᵥ (B.val *ᵥ Q.v)) = 0 := by
      unfold dotProduct
      simp_rw [← L.R.eval Q.v Q.sv,mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      have eq : betaForm d i.val B.val = L.word l i := congrFun hB i
      simp_rw [eq]
      by_cases hi : L.word l i = 0
      · simp [hi]
      have z := (L.word_support cover i hi).2
      calc
        _ = (r ⬝ᵥ point d Q.v i.val) * L.word l i * gammaForm d i.val C := by
          simp only [dotProduct,sum_mul]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [z,zero_mul,zero_mul]
    simpa only [C,one_mul,mul_one,Pi.zero_apply,smul_eq_mul,Frame.outer_mulVec,dotProduct_smul,single_dotProduct,hw] using he
  have hn' := independent_move P Q hn L.t L.valid
  obtain ⟨u,hu,hu'⟩ := Conductor.dual L.R.nv hn'
  obtain ⟨x,hx⟩ := Conductor.lift_shape P.ns L.R.nv hn' L.R.sv Q.sv hu hu' B.val B.property
  rw [hz,zero_vecMulVec,zero_add] at hx
  refine ⟨x,?_⟩
  funext i
  rw [P.row_apply,← hx]
  exact congrFun hB i

end Fork

structure PlaneRow (P Q : Setup d s) (l r : Vec 3 K) where
  v : Vec 3 K
  nz : P.rows v ≠ 0
  plane : ∀ i : P.J, P.rows v i ≠ 0 →
    InPlane l (point d P.v i.val) (point d Q.v i.val)
  outside : ∀ i : P.J, P.rows v i ≠ 0 → r ⬝ᵥ point d P.v i.val ≠ 0 ∨
    r ⬝ᵥ point d Q.v i.val ≠ 0

structure Two (P Q : Setup d s) where
  l : Vec 3 K
  r : Vec 3 K
  nl : l ≠ 0
  nr : r ≠ 0
  left : PlaneRow P Q l r
  right : PlaneRow P Q r l
  zero : ∀ a ∈ rays P, l ⬝ᵥ a = 0 ∨ r ⬝ᵥ a = 0

lemma Fork.planeRow (L : Fork P Q) (hn : Q.v ∉ K ∙ P.v) {l r : Vec 3 K}
    (hl : l ≠ 0) (hr : r ≠ 0) (ha : Avoid P Q r L.t)
    (cover : ∀ i : P.J, L.z.val.2 i ≠ 0 →
      SplitPlanes r l (point d P.v i.val) (point d Q.v i.val)) :
    Nonempty (PlaneRow P Q l r) := by
  obtain ⟨v,hv⟩ := L.row_word hn hl cover
  refine ⟨⟨v,by rw [hv]; exact L.nz hn r hr ha,by rw [hv]; exact L.word_support cover,?_⟩⟩
  rw [hv]
  intro i hi
  by_contra! miss
  exact (right_ne_zero_of_mul hi) (L.slide_zero (i := i) miss)

lemma Fork.two (L : Fork P Q) (hn : Q.v ∉ K ∙ P.v) : Nonempty (Two P Q) := by
  obtain ⟨left⟩ := L.planeRow hn L.left L.right L.avoid_r (fun i hi => (L.active i hi).symm)
  obtain ⟨right⟩ := L.planeRow hn L.right L.left L.avoid_l L.active
  exact ⟨⟨L.l,L.r,L.left,L.right,left,right,L.zero⟩⟩

namespace Two
variable (T : Two P Q)

def flip : Two P Q :=
  ⟨T.r,T.l,T.nr,T.nl,T.right,T.left,fun a ha => (T.zero a ha).symm⟩

lemma disjoint (i : P.J) (hi : P.rows T.left.v i ≠ 0) : P.rows T.right.v i = 0 := by
  by_contra hn
  have h := T.left.outside i hi
  exact h.elim (fun h => h (T.right.plane i hn).1) (fun h => h (T.right.plane i hn).2)

lemma independent : LinearIndependent K ![P.rows T.left.v,P.rows T.right.v] := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp T.left.nz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp T.right.nz
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  rw [Fin.sum_univ_two] at hc
  have hi' := congrFun hc i
  have hj' := congrFun hc j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
    T.disjoint _ hi,Pi.zero_apply,mul_zero,add_zero] at hi'
  have hj0 : P.rows T.left.v j = 0 := T.flip.disjoint j hj
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
    hj0,Pi.zero_apply,mul_zero,zero_add] at hj'
  obtain rfl | rfl : k = 0 ∨ k = 1 := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k
  · exact (mul_eq_zero.mp hi').resolve_right hi
  · exact (mul_eq_zero.mp hj').resolve_right hj

end Two
end
end MatrixAlgebras.R017773.RayDimension
