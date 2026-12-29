import MatrixAlgebras.R017773.Frontier

/-!
The physical count for the second conductor. There is a relation
on the three second-product matrices common to all conductor words,
whose three vector coefficients are not all multiples of v.
-/
namespace MatrixAlgebras.R017773.SecondRelation
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Quadrics
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def system : Triple K →ₗ[K] (Fin r → K) where
  toFun T i := ∑ a, ∑ e, point d v i a * (U d i *ᵥ T a e) e
  map_add' T L := by
    funext i
    simp only [Pi.add_apply,Matrix.add_apply,mulVec,dotProduct,mul_add,sum_add_distrib]
  map_smul' c T := by
    funext i
    simp only [Pi.smul_apply,Matrix.smul_apply,mulVec,dotProduct,smul_eq_mul,
      RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma large (size : r ≤ 21) : 6 ≤ Module.finrank K (system d v).ker := by
  have h := (system d v).finrank_range_add_finrank_ker
  have hu := Submodule.finrank_le (system d v).range
  rw [show Module.finrank K (Triple K) = 27 by
    rw [Module.finrank_pi_fintype]; simp [Mat,Module.finrank_matrix]] at h
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hu
  omega

lemma equation (T : ↥(system d v).ker) (e : Fin 3) (B : ↥(Z d v)) :
    ∑ a, (B.val.1 a).val *ᵥ T.val a e = 0 := by
  funext j
  let C := vecMulVec (Pi.single e (1 : K)) (Pi.single j 1)
  have key (a k : Fin 3) :
      ∑ i, B.val.2 i * (point d v i a * (U d i *ᵥ T.val a k) k) * gamma d i C =
      if k = e then ((B.val.1 a).val *ᵥ T.val a k) j else 0 := by
    have h := Internal.pair (d := d) (I := univ) (C := C) (fun _ hi => (hi (mem_univ _)).elim)
      (Pi.single k 1) (T.val a k) (B.val.1 a).val
    simp only [External.b,single_dotProduct,one_mul,C,Frame.outer_mulVec,Pi.smul_apply,
      smul_eq_mul,Pi.single_apply,mul_ite,mul_zero,mul_one] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i _
    rw [(second_iff d v _).mp B.property i a]
    simp only [C]
    ring
  have zero (i : Fin r) : (∑ a, ∑ k, point d v i a * (U d i *ᵥ T.val a k) k) = 0 :=
    congrFun (show system d v T.val = 0 from T.property) i
  calc
    _ = ∑ a, ∑ k, ∑ i, B.val.2 i * (point d v i a * (U d i *ᵥ T.val a k) k) * gamma d i C := by
      simp_rw [key]
      simp [Finset.sum_apply]
    _ = ∑ i, B.val.2 i * (∑ a, ∑ k, point d v i a * (U d i *ᵥ T.val a k) k) * gamma d i C := by
      simp only [mul_sum,sum_mul]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = 0 := sum_eq_zero fun i _ => by rw [zero,mul_zero,zero_mul]

lemma diag [CharZero K] (T : Mat K) (h : ∀ a k, T a k + T k a = 0)
    (a : T 0 1 = 0) (b : T 0 2 = 0) (c : T 1 2 = 0) : T = 0 := by
  have hh (i : Fin 3) : T i i = 0 := by
    have he := h i i
    rw [← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  have h10 := h 1 0
  have h20 := h 2 0
  have h21 := h 2 1
  simp only [a,b,c,add_zero] at h10 h20 h21
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,b,c,h10,h20,h21,hh]

def block (c : Fin 3) (T : ↥(system d v).ker) : Mat K := of fun a e => T.val a e c

lemma block_zero {T : ↥(system d v).ker} {c : Fin 3} (hc : v c ≠ 0)
    (all : ∀ a e, T.val a e ∈ K ∙ v)
    (hz : block d v c T = 0) : T = 0 := by
  apply Subtype.ext
  change T.val = 0
  funext a
  ext e k
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (all a e)
  have eq : T.val a e c = 0 := congrArg (fun M : Mat K => M a e) hz
  rw [← hb,Pi.smul_apply,smul_eq_mul] at eq
  rw [← hb,(mul_eq_zero.mp eq).resolve_right hc,zero_smul]
  rfl

lemma block_eval {T : ↥(system d v).ker} (c : Fin 3)
    (all : ∀ a e, T.val a e ∈ K ∙ v)
    (i : Fin r) : point d v i ⬝ᵥ (block d v c T *ᵥ point d v i) = 0 := by
  have key (a e : Fin 3) : T.val a e c * point d v i e =
      v c * (U d i *ᵥ T.val a e) e := by
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (all a e)
    rw [← hb,mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    unfold point
    ring
  have zero : (∑ a, ∑ e, point d v i a * (U d i *ᵥ T.val a e) e) = 0 :=
    congrFun (show system d v T.val = 0 from T.property) i
  calc
    _ = v c * (∑ a, ∑ e, point d v i a * (U d i *ᵥ T.val a e) e) := by
      change (∑ a, point d v i a * ∑ e, T.val a e c * point d v i e) = _
      simp only [key,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [zero,mul_zero]

section
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
variable (d : SquareAlgorithm F r) (v : Vec 3 F)

theorem common (size : r ≤ 21) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (hs : Stable d v) (nz : 0 < Module.finrank F (Z d v)) :
    ∃ f : Fin 3 → Vec 3 F, (∃ a, f a ∉ F ∙ v) ∧
      ∀ B : ↥(Z d v), ∑ a, (B.val.1 a).val *ᵥ f a = 0 := by
  obtain ⟨c,hc⟩ := nonzero_coord hv
  obtain ⟨B,hne,_⟩ := ZThree.vanishing d v ∅ (by simpa using nz)
  let f : ↥(system d v).ker →ₗ[F] Vec 3 F := {
    toFun := fun T => ![T.val 0 1 c,T.val 0 2 c,T.val 1 2 c]
    map_add' := fun T L => by funext i; fin_cases i <;> rfl
    map_smul' := fun a T => by funext i; fin_cases i <;> rfl }
  have hn : ¬ Function.Injective f := by
    intro h
    have hu := LinearMap.finrank_le_finrank_of_injective h
    have hl := large d v size
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hu
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨T,hT,ne⟩ := hn
  obtain ⟨a,e,he⟩ : ∃ a e, T.val a e ∉ F ∙ v := by
    by_contra! all
    have skew := no_conic d v hs hp cov B hne (block d v c T) (fun i _ => block_eval d v c all i)
    exact ne (block_zero d v hc all (diag _ skew (congrFun hT 0) (congrFun hT 1) (congrFun hT 2)))
  exact ⟨fun j => T.val j e,⟨a,he⟩,equation d v T e⟩

end

/-- A pair of columns of the second conductor admitting a common relation.
The first three vectors z, v, w form a basis. -/
structure Relation where
  z : Vec 3 K
  w : Vec 3 K
  l : Vec 3 K
  x : Vec 3 K
  y : Vec 3 K
  hz : l ⬝ᵥ z ≠ 0
  lv : l ⬝ᵥ v = 0
  lw : l ⬝ᵥ w = 0
  nw : w ∉ K ∙ v
  nx : x ≠ 0
  eq : ∀ B, X d v x B z + X d v y B w = 0

theorem relation_of_common (hv : v ≠ 0) (f : Fin 3 → Vec 3 K) {j : Fin 3} (nj : f j ∉ K ∙ v)
    (h : ∀ B : ↥(Z d v), ∑ a, (B.val.1 a).val *ᵥ f a = 0) : Nonempty (Relation d v) := by
  obtain ⟨l,lv,lz⟩ := Conductor.dual hv nj
  have hz : l ⬝ᵥ f j ≠ 0 := by rw [lz]; exact one_ne_zero
  obtain ⟨w,lw,nw⟩ := Internal.perpendicular (a := l) hv
  choose x t y he using fun a => Internal.basis hz lv lw hv nw (f a)
  have nx : x ≠ 0 := by
    intro hx
    have hh := congrArg (fun u => l ⬝ᵥ u) (he j)
    simp [hx,dotProduct_add,dotProduct_smul,lv,lw,lz] at hh
  refine ⟨⟨f j,w,l,x,y,hz,lv,lw,nw,nx,?_⟩⟩
  intro B
  have zeros (a : Fin 3) : (B.val.1 a).val *ᵥ v = 0 := (B.val.1 a).property
  change (∑ a, x a • B.val.1 a : ↥(evaluate v).ker).val *ᵥ f j +
    (∑ a, y a • B.val.1 a : ↥(evaluate v).ker).val *ᵥ w = 0
  rw [Submodule.coe_sum,Submodule.coe_sum,Matrix.sum_mulVec,Matrix.sum_mulVec,
    ← sum_add_distrib,← h B]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [he a]
  simp only [mulVec_add,mulVec_smul,zeros,smul_zero,add_zero,Submodule.coe_smul,smul_mulVec]

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
variable (d : SquareAlgorithm F r) (v : Vec 3 F)

theorem relation (size : r ≤ 21) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (hs : Stable d v) (nz : 0 < Module.finrank F (Z d v)) :
    Nonempty (Relation d v) := by
  obtain ⟨f,⟨j,hj⟩,h⟩ := common d v size hv hp cov hs nz
  exact relation_of_common d v hv f hj h

end
end MatrixAlgebras.R017773.SecondRelation

