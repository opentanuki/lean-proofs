import MatrixAlgebras.R017773.ProductGrowth

/-!
Strict physical bound at length 21. If every available physical
dimension is used by six unrestricted tests and the three extra
projected tests, the dual three-space has a basis of rank-one
matrices. A single such matrix contradicts coverage of the second
factor on every projected open set.
-/

namespace MatrixAlgebras.R017773.Five
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
noncomputable section
set_option synthInstance.maxSize 256
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

abbrev L := (E d v).dualAnnihilator

lemma dimension (six : Module.finrank K (E d v) ≤ 6) : 3 ≤ Module.finrank K (L d v) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (E d v)
  simp only [Mat,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self] at h
  have h' : Module.finrank K (E d v) + Module.finrank K (L d v) = 9 := h
  omega

/-- Equality in the physical dimension bound forces one common
evaluation direction for all the functionals in the dual space. -/
theorem equality (size : Module.finrank K (H d v univ) ≤ 9 + 2 * Module.finrank K (E d v))
    (i : Fin 3) (hi : v i ≠ 0) (T : ↥(L d v)) (Y : Triple K) (hY : Y ∈ H d v univ) :
    ∀ b, T.val (Y b) = (T.val (Y i) / v i) * v b := by
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let F := (three d v j k).codRestrict (H d v univ) (three_mem d v j k)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have zero : three d v j k f = 0 := congrArg Subtype.val hf
    have h₁ : f.1 = 0 := by
      simpa [three,Pi.single_apply,hij,hik,hi] using congrFun zero i
    have h₂ : f.2.1.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk] using congrFun zero j
    have h₃ : f.2.2.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk.symm] using congrFun zero k
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))
  have dim : Module.finrank K (Mat K × ↥(E d v) × ↥(E d v)) = 9 + 2 * Module.finrank K (E d v) := by
    rw [Module.finrank_prod,Module.finrank_prod,two_mul]
    simp [Mat,Module.finrank_matrix]
  have same : Module.finrank K (Mat K × ↥(E d v) × ↥(E d v)) =
      Module.finrank K (H d v univ) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    rw [dim]
    exact size
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mp inj ⟨Y,hY⟩
  have hy : three d v j k f = Y := congrArg Subtype.val hf
  have ha := (Submodule.mem_dualAnnihilator _).mp T.property _ f.2.1.property
  have hb := (Submodule.mem_dualAnnihilator _).mp T.property _ f.2.2.property
  intro b
  rw [← hy]
  simp only [three,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,ha,hb,smul_eq_mul,
    mul_zero,add_zero]
  rw [mul_div_cancel_left₀ _ hi,mul_comm]

def Y (i : Fin r) : Triple K :=
  fun b => vecMulVec (point d v i) (V d i b)

lemma y_mem (i : Fin r) : Y d v i ∈ H d v univ := by
  apply criterion (Pi.single i 1) (fun j hj => (hj (mem_univ _)).elim)
  intro b a e
  simp [Pi.single_apply,Y,vecMulVec_apply]

def coeff (c : Fin 3) (i : Fin r) : ↥(L d v) →ₗ[K] K where
  toFun T := T.val (Y d v i c) / v c
  map_add' T T' := by simp [add_div]
  map_smul' t T := by simp [mul_div_assoc]

def mat (T : ↥(L d v)) : Mat K := of fun e a =>
  T.val (vecMulVec (Pi.single a 1) (Pi.single e 1))

lemma eval (T : ↥(L d v)) (p x : Vec 3 K) :
    T.val (vecMulVec p x) = x ⬝ᵥ (mat d v T *ᵥ p) := by
  have eq : vecMulVec p x =
      ∑ e, ∑ a, (x e * p a) • vecMulVec (Pi.single a (1 : K)) (Pi.single e (1 : K)) := by
    ext j k
    simp [vecMulVec_apply,Matrix.sum_apply,Pi.single_apply,mul_ite,mul_comm]
  rw [eq]
  simp only [map_sum,map_smul,smul_eq_mul,dotProduct,Matrix.mulVec,mat,of_apply,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem detected (c : Fin 3) (hc : v c ≠ 0) (T : ↥(L d v))
    (zero : ∀ i ∈ univ, coeff d v c i T = 0) : T = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro C
  have h : (∑ i, gamma d i C • Y d v i c) = v c • C := by
    ext a e
    simp only [Y,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
    rw [← projected_identity d]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have h₁ := congrArg T.val h
  rw [map_sum,map_smul,smul_eq_mul] at h₁
  apply (mul_eq_zero.mp (show v c * T.val C = 0 from ?_)).resolve_left hc
  rw [← h₁]
  apply sum_eq_zero
  intro i hi
  have hz : T.val (Y d v i c) / v c = 0 := zero i hi
  rw [div_eq_zero_iff] at hz
  rw [map_smul,hz.resolve_right hc,smul_zero]

lemma equation (size : Module.finrank K (H d v univ) ≤ 9 + 2 * Module.finrank K (E d v))
    (c : Fin 3) (hc : v c ≠ 0) (T : ↥(L d v)) (i : Fin r) :
    V d i *ᵥ (mat d v T *ᵥ point d v i) = coeff d v c i T • v := by
  funext b
  change V d i b ⬝ᵥ (mat d v T *ᵥ point d v i) = coeff d v c i T * v b
  rw [← eval]
  exact equality d v size c hc T _ (y_mem d v i) b

/-- A basis of three labels, each supplying a separate matrix T
in the common kernel. -/
structure Tests where
  S : Support r
  count : 3 ≤ S.card
  T : ↥S → Mat K
  hit : ∀ i : S, V d i.val *ᵥ (T i *ᵥ point d v i.val) = v
  miss : ∀ i j : S, j ≠ i → T i *ᵥ point d v j.val = 0
  maps : ∀ i : S, ∀ j, V d j *ᵥ (T i *ᵥ point d v j) ∈ K ∙ v

lemma tests (six : Module.finrank K (E d v) ≤ 6) (size : Module.finrank K (H d v univ) ≤ 9 + 2 * Module.finrank K (E d v))
    (hv : v ≠ 0) (reg : Regular d v) : Nonempty (Tests d v) := by
  classical
  obtain ⟨c,hc⟩ := nonzero_coord hv
  obtain ⟨S,_,hS,e,he⟩ := exists_eval_basis_in (F := K) (M := ↥(L d v)) univ (coeff d v c) (detected d v c hc)
  let A (i : S) := e.symm (Pi.single i 1)
  have diag (i j : S) : V d j.val *ᵥ (mat d v (A i) *ᵥ point d v j.val) =
      if j = i then v else 0 := by
    rw [equation d v size c hc,← he]
    simp [A,Pi.single_apply,ite_smul]
  have hit (i : S) : V d i.val *ᵥ (mat d v (A i) *ᵥ point d v i.val) = v := by
    simp [diag]
  refine ⟨⟨S,(dimension d v six).trans hS.ge,fun i => mat d v (A i),hit,?_,?_⟩⟩
  · intro i j hji
    apply reg j.val ⟨_,hit j⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,diag,ite_eq_right hji,mulVec_zero]
  · intro i j
    exact Submodule.mem_span_singleton.mpr ⟨_,(equation d v size c hc (A i) j).symm⟩

namespace Tests
variable {d v} (P : Tests d v)

def coordinates : (↥P.S → K) →ₗ[K] Vec 3 K where
  toFun f := ∑ i : P.S, f i • point d v i.val
  map_add' f g := by simp [add_smul,sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum,mul_smul]

lemma apply_coords (i : P.S) (f : ↥P.S → K) :
    P.T i *ᵥ P.coordinates f = f i • (P.T i *ᵥ point d v i.val) := by
  change P.T i *ᵥ ∑ j : P.S, f j • point d v j.val = _
  rw [mulVec_sum,sum_eq_single_of_mem i (mem_univ _),mulVec_smul]
  intro j _ hji
  rw [mulVec_smul,P.miss i j hji,smul_zero]

lemma nonzero (hv : v ≠ 0) (i : P.S) : P.T i *ᵥ point d v i.val ≠ 0 := by
  intro hz
  apply hv
  rw [← P.hit i,hz,mulVec_zero]

lemma inj (hv : v ≠ 0) : Function.Injective P.coordinates := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  funext i
  have hh := P.apply_coords i f
  rw [hf,mulVec_zero] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right (P.nonzero hv i)

lemma surj (hv : v ≠ 0) : Function.Surjective P.coordinates := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp (P.inj hv)
  apply le_antisymm (LinearMap.finrank_le_finrank_of_injective (P.inj hv))
  simpa [Vec,Module.finrank_fintype_fun_eq_card] using P.count

include P in
lemma impossible (hv : v ≠ 0) (cov : Covers d v) : False := by
  obtain ⟨j,hj⟩ := nonzero_coord hv
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < P.S.card by exact lt_of_lt_of_le (by decide : 0 < 3) P.count)
  let i : P.S := ⟨k,hk⟩
  let u := V d k j ᵥ* P.T i
  have hu : u ≠ 0 := by
    intro h
    apply hj
    have key : V d k j ⬝ᵥ (P.T i *ᵥ point d v k) = v j := congrFun (P.hit i) j
    rw [dotProduct_mulVec] at key
    exact key.symm.trans (by rw [show V d k j ᵥ* P.T i = 0 from h,zero_dotProduct])
  obtain ⟨y,hy,hyv,_⟩ := common_kernel (Placement.row v) (Placement.row v)
  have hz : y ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans hyv
  apply Matrix.vecMulVec_ne_zero (P.nonzero hv i) hy
  apply cov u hu
  intro l hl
  obtain ⟨f,hf⟩ := P.surj hv (point d v l)
  have he := P.apply_coords i f
  rw [hf] at he
  have hn : f i ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    apply hl
    unfold u
    rw [← dotProduct_mulVec,he,dotProduct_zero]
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (P.maps i l)
  rw [he,mulVec_smul] at ht
  rw [Frame.eval_row,← dotProduct_mulVec]
  apply mul_left_cancel₀ hn
  rw [mul_zero,← smul_eq_mul,← dotProduct_smul,← ht,dotProduct_smul,hz,smul_zero]

end Tests

theorem strict_physical (size : r ≤ 21) (hv : v ≠ 0) (reg : Regular d v) (cov : Covers d v) :
    9 + 2 * Module.finrank K (E d v) < Module.finrank K (H d v univ) := by
  by_contra! h
  have lim := global_bound d v hv
  obtain ⟨P⟩ := tests d v (by omega) h hv reg
  exact P.impossible hv cov

theorem strict (size : r ≤ 21) (hv : v ≠ 0) (reg : Regular d v) (cov : Covers d v) :
    9 + 2 * Module.finrank K (E d v) < r := by
  exact (strict_physical d v size hv reg cov).trans_le ((Physical.rank d v univ).trans (by simp))

theorem bound (size : r ≤ 21) (hv : v ≠ 0) (reg : Regular d v) (cov : Covers d v) :
    Module.finrank K (E d v) ≤ 5 := by
  have := strict d v size hv reg cov
  omega

theorem planar_of_four (size : r ≤ 21) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (reg : Regular d v) (cov : Covers d v) (many : 4 ≤ Module.finrank K (D d v)) :
    ∃ C ∈ D d v, C ≠ 0 ∧ planar d v C := by
  by_contra! h
  have le := first_growth d v hv hp (fun C hC hp => not_ne_iff.mp fun hn => h C hC hn hp)
  have five := bound d v size hv reg cov
  omega

end
end MatrixAlgebras.R017773.Five

