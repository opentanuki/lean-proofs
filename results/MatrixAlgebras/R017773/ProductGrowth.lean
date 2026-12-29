import MatrixAlgebras.R017773.Physical

/-!
Both conductor products grow by at least two dimensions unless there
is a planar support. The second conductor has no planar support after
generic projection. The arguments use finite-dimensional linear algebra
and finite avoidance over an infinite field. -/

namespace MatrixAlgebras.R017773.ProductGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

/-- With at most two coordinates prescribed, a nonzero row kills them all. -/
lemma avoid_two (p : Fin r → Vec 3 K) (J : Support r) (size : J.card ≤ 2) :
    ∃ u : Vec 3 K, u ≠ 0 ∧ ∀ i ∈ J, u ⬝ᵥ p i = 0 := by
  by_contra! h
  let f := fun i => Placement.row (p i)
  have inj (u : Vec 3 K) (hu : ∀ i ∈ J, f i u = 0) : u = 0 := by
    by_contra hn
    obtain ⟨i,hi,hne⟩ := h u hn
    exact hne ((dotProduct_comm _ _).trans (hu i hi))
  obtain ⟨_,sub,n,_⟩ := exists_eval_basis_in _ _ inj
  have le := (card_le_card sub).trans size
  rw [n] at le
  simp [Vec,Module.finrank_fintype_fun_eq_card] at le

/-- Eliminate two coordinates of any detecting set by choosing a row. -/
theorem growth {A : Type*} [AddCommGroup A] [Module K A] [Module.Finite K A]
    (p : Fin r → Vec 3 K) (S : Support r) (f : Vec 3 K → Fin r → A →ₗ[K] K)
    (van : ∀ u i, u ⬝ᵥ p i = 0 → ∀ x, f u i x = 0)
    (det : ∀ u, u ≠ 0 → ∀ x, (∀ i ∈ S, f u i x = 0) → x = 0) :
    Module.finrank K A ≤ S.card - 2 := by
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (min_le_left S.card 2)
  obtain ⟨u,hu,hz⟩ := avoid_two p J (hc.le.trans (min_le_right _ _))
  have inj (x : A) (hx : ∀ i ∈ S \ J, f u i x = 0) : x = 0 := by
    apply det u hu x
    intro i hi
    by_cases hj : i ∈ J
    · exact van u i (hz i hj) x
    · exact hx i (mem_sdiff.mpr ⟨hi,hj⟩)
  obtain ⟨_,sub,n,_⟩ := exists_eval_basis_in _ _ inj
  have le := card_le_card sub
  rw [n,card_sdiff_of_subset hJ,hc] at le
  omega

variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def planar (C : Triple K) : Prop :=
  ∃ u : Vec 3 K, u ≠ 0 ∧ ∀ i ∈ support d C, u ⬝ᵥ point d v i = 0

def first_product (u : Vec 3 K) : ↥(D d v) →ₗ[K] Mat K where
  toFun C := combine (C := C.val) u
  map_add' C T := by simp [combine,smul_add,sum_add_distrib]
  map_smul' c C := by
    simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_smul,Pi.smul_apply,
      Finset.smul_sum,RingHom.id_apply]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem first_growth (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (none : ∀ C ∈ D d v, planar d v C → C = 0) :
    Module.finrank K (D d v) ≤ Module.finrank K (E d v) - 2 := by
  obtain ⟨S,hS,test⟩ := detect d v univ hv
  rw [← show S.card = Module.finrank K (E d v) from hS]
  let f := fun u i => (External.gammaForm d i).comp (first_product d v u)
  apply growth (point d v) S f
  · intro u i hi C
    by_cases hs : i ∈ support d C.val
    · exact (combine_eval hp C.property u i hs).mpr hi
    have hz (a) : External.gammaForm d i (C.val a) = 0 := on_support d C.val a i hs
    change External.gammaForm d i (∑ a, u a • C.val a) = 0
    simp [map_sum,hz]
  intro u hu C h
  have zero := test _ (combine_mem hv hp C.property (subset_univ _) u) h
  apply Subtype.ext
  apply none _ C.property
  refine ⟨u,hu,fun i hi => ?_⟩
  apply (combine_eval hp C.property u i hi).mp
  simp [zero,gamma]

theorem planar_of_five (size : r ≤ 21) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (many : 5 ≤ Module.finrank K (D d v)) :
    ∃ C ∈ D d v, C ≠ 0 ∧ planar d v C := by
  by_contra! h
  have le := first_growth d v hv hp (fun C hC hp => not_ne_iff.mp fun hn => h C hC hn hp)
  have bound := global_bound d v hv
  omega

/-- The second factors on each projected open set span all matrices. -/
def Covers : Prop :=
  ∀ u : Vec 3 K, u ≠ 0 → ∀ B : Mat K, (∀ i, u ⬝ᵥ point d v i ≠ 0 → beta d B i = 0) → B = 0

/-- Common nullspace of all second-factor tests vanishing on J. -/
def bad (J : Support r) : Submodule K (Vec 3 K) where
  carrier := {v | ∀ B : Mat K, (∀ i ∈ J, beta d B i = 0) → B *ᵥ v = 0}
  zero_mem' B _ := mulVec_zero B
  add_mem' hx hy B h := by rw [mulVec_add,hx B h,hy B h,add_zero]
  smul_mem' t x hx B h := by rw [mulVec_smul,hx B h,smul_zero]

lemma covers (avoid : ∀ J, v ∈ bad d J → bad d J = ⊤) : Covers d v := by
  classical
  intro u hu B hB
  let J := univ.filter fun i => u ⬝ᵥ point d v i ≠ 0
  obtain ⟨j,hj⟩ := nonzero_coord hu
  have mem : v ∈ bad d J := by
    intro T ht
    funext e
    have he := External.evaluated d u v T (vecMulVec (Pi.single j 1) (Pi.single e 1))
    rw [sum_eq_zero (fun i _ => ?_),vecMul_vecMulVec,dotProduct_single_one] at he
    · have eq : u j * (T *ᵥ v) e = 0 := by simpa [Pi.single_apply] using he.symm
      exact (mul_eq_zero.mp eq).resolve_left hj
    · by_cases hi : u ⬝ᵥ point d v i = 0
      · have hz : External.b d u i v = 0 := hi
        rw [hz,zero_mul,zero_mul]
      · rw [ht i (mem_filter.mpr ⟨mem_univ _,hi⟩),mul_zero,zero_mul]
  apply Matrix.ext_of_mulVec_single
  intro c
  rw [zero_mulVec]
  have all : Pi.single c 1 ∈ bad d J := by rw [avoid J mem]; exact Submodule.mem_top
  exact all B (fun i hi => hB i (mem_filter.mp hi).2)

private theorem avoid [Infinite K] {ι : Type*} [Finite ι] (p : ι → Submodule K (Vec 3 K)) :
    ∃ v, ∀ i, v ∈ p i → p i = ⊤ := by
  classical
  let J := {i // p i ≠ ⊤}
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : J => p i.val) (fun i => i.property)
  exact ⟨v,fun i hi => by_contra fun hn => hv ⟨i,hn⟩ hi⟩

def Regular : Prop :=
  ∀ i, v ∈ (V d i).mulVecLin.range → Function.Injective (V d i).mulVecLin

theorem exists_regular [Infinite K] (d : SquareAlgorithm K r) : ∃ v, Generic d v ∧ Covers d v ∧ Regular d v := by
  let p : Option (Fin r ⊕ Support r × Fin r) → Submodule K (Vec 3 K)
    | none => ⊥
    | some (.inl i) => (U d i).mulVecLin.ker
    | some (.inr (I,i)) => (columnSpace d I).comap (U d i).mulVecLin
  obtain ⟨w,ha⟩ := avoid (Sum.elim p (Sum.elim (bad d) (fun i => (V d i).mulVecLin.range)))
  have hw : ∀ i, w ∈ p i → p i = ⊤ := fun i => ha (.inl i)
  refine ⟨w,⟨?_,?_,?_⟩,covers d w (fun J => ha (.inr (.inl J))),
    fun i hi => LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp (ha (.inr (.inr i)) hi))⟩
  · intro e
    have zero : (⊥ : Submodule K (Vec 3 K)) = ⊤ := hw none (by rw [e]; exact Submodule.zero_mem _)
    exact bot_ne_top zero
  · intro i hi
    have he : (U d i).mulVecLin.ker = ⊤ := hw (some (.inl i)) hi
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec]
    exact (show Pi.single j 1 ∈ (U d i).mulVecLin.ker by rw [he]; exact Submodule.mem_top)
  · intro I i hi z
    have he : (columnSpace d I).comap (U d i).mulVecLin = ⊤ := hw (some (.inr (I,i))) hi
    exact (show z ∈ (columnSpace d I).comap (U d i).mulVecLin by rw [he]; exact Submodule.mem_top)

theorem exists_both [Infinite K] (d : SquareAlgorithm K r) : ∃ v, Generic d v ∧ Covers d v := by
  obtain ⟨v,hv,h,_⟩ := exists_regular d
  exact ⟨v,hv,h⟩

lemma six (hv : v ≠ 0) : Module.finrank K (evaluate v).ker = 6 := by
  obtain ⟨c,hc⟩ := nonzero_coord hv
  have surj : Function.Surjective (evaluate v) := by
    intro x
    refine ⟨vecMulVec x (Pi.single c (v c)⁻¹),?_⟩
    change vecMulVec _ _ *ᵥ v = x
    rw [Frame.outer_mulVec,single_dotProduct,inv_mul_cancel₀ hc,one_smul]
  have h := (evaluate v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at h
  simp [Vec,Mat,Module.finrank_matrix,Module.finrank_fintype_fun_eq_card] at h
  exact Nat.add_left_cancel (show 3 + Module.finrank K (evaluate v).ker = 3 + 6 from h)

lemma second_zero (cover : Covers d v) (hp : ∀ i, point d v i ≠ 0)
    {u : Vec 3 K} (hu : u ≠ 0) (B : ↥(Z d v))
    (hz : ∀ i, B.val.2 i * (u ⬝ᵥ point d v i) = 0) : B = 0 := by
  have eq := (second_iff d v B.val).mp B.property
  have zero (a) : (B.val.1 a).val = 0 := by
    apply cover u hu
    intro i hi
    rw [eq,(mul_eq_zero.mp (hz i)).resolve_right hi,zero_mul]
  apply Subtype.ext
  apply Prod.ext
  · exact funext fun a => Subtype.ext (zero a)
  funext i
  obtain ⟨a,ha⟩ := nonzero_coord (hp i)
  have h := eq i a
  rw [zero] at h
  exact (mul_eq_zero.mp (show B.val.2 i * point d v i a = 0 by rw [← h]; simp [beta])).resolve_right ha

def second_product (u : Vec 3 K) : ↥(Z d v) →ₗ[K] ↥(evaluate v).ker where
  toFun B := ∑ a, u a • B.val.1 a
  map_add' B T := by simp [smul_add,sum_add_distrib]
  map_smul' c B := by
    simp only [Submodule.coe_smul,Prod.smul_fst,Pi.smul_apply,Finset.smul_sum,RingHom.id_apply]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

def sample (i : Fin r) : ↥(evaluate v).ker →ₗ[K] K :=
  (External.betaForm d i).comp (evaluate v).ker.subtype

lemma second_eval (u : Vec 3 K) (i : Fin r) (B : ↥(Z d v)) :
    sample d v i (second_product d v u B) = B.val.2 i * (u ⬝ᵥ point d v i) := by
  have he (a) : sample d v i (B.val.1 a) = B.val.2 i * point d v i a :=
    (second_iff d v B.val).mp B.property i a
  change sample d v i (∑ a, u a • B.val.1 a) = _
  rw [map_sum,dotProduct,mul_sum]
  exact sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,he]; ring

/-- A six-dimensional test space admits six detecting coordinates.
Killing two of them gives the upper bound four. -/
theorem second_growth (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cover : Covers d v) :
    Module.finrank K (Z d v) ≤ 4 := by
  have inj (B : ↥(evaluate v).ker) (h : ∀ i ∈ univ, sample d v i B = 0) : B = 0 :=
    Subtype.ext (cover v hv _ (fun i _ => h i (mem_univ _)))
  obtain ⟨S,_,hS,e,he⟩ := exists_eval_basis_in _ _ inj
  rw [six v hv] at hS
  have det (B : ↥(evaluate v).ker) (h : ∀ i ∈ S, sample d v i B = 0) : B = 0 := by
    apply e.injective
    rw [map_zero]
    funext i
    rw [he]
    exact h _ i.property
  let f := fun u i => (sample d v i).comp (second_product d v u)
  suffices h : Module.finrank K (Z d v) ≤ S.card - 2 by rw [hS] at h; exact h
  refine growth (A := ↥(Z d v)) (point d v) S f ?_ ?_
  · intro u i hi B
    rw [LinearMap.comp_apply,second_eval,hi,mul_zero]
  intro u hu B h
  have hz := det (second_product d v u B) h
  apply second_zero d v cover hp hu B
  intro i
  rw [← second_eval,hz,map_zero]

end
end MatrixAlgebras.R017773.ProductGrowth

