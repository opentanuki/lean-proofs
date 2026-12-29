import MatrixAlgebras.R017773.ZThree
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
Joint symmetrizers from the first physical space and the second
conductor. A large second conductor gives a strong pointwise
restriction on the possible simultaneous symmetrizers. -/

namespace MatrixAlgebras.R017773.Joint
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def X (u : Vec 3 K) (B : ↥(Z d v)) (w : Vec 3 K) :=
  (second_product d v u B).val *ᵥ w

def Sym (T : Mat K) : Prop :=
  ∀ (B : ↥(Z d v)) (w u z : Vec 3 K),
    u ⬝ᵥ (T *ᵥ X d v z B w) = z ⬝ᵥ (T *ᵥ X d v u B w)

lemma entry {T : Mat K} (ht : T ∈ E d v) (w : Vec 3 K) :
    ∃ f : Fin r → K,
      ∀ u : Vec 3 K, ∀ B : Mat K, u ⬝ᵥ (T *ᵥ (B *ᵥ w)) =
        ∑ i, f i * (u ⬝ᵥ point d v i) * beta d B i := by
  obtain ⟨g,hg⟩ := ht w
  let f := fun i => g ⟨i,mem_univ _⟩
  have key (a c e : Fin 3) : w c * T a e = ∑ i, point d v i a * V d i c e * f i := by
    have hh : (∑ i : ↥(univ : Support r), point d v i.val a * V d i.val c e * f i.val) =
        w c * T a e := congrArg (fun y : Triple K => y c a e) hg
    rw [← hh]
    exact (sum_coe_sort univ (fun i => point d v i a * V d i c e * f i))
  refine ⟨f,fun u B => ?_⟩
  calc
    _ = ∑ a, ∑ e, ∑ c, u a * B e c * (w c * T a e) := by
      simp only [mulVec,dotProduct,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ e, ∑ c, ∑ i, u a * B e c * (point d v i a * V d i c e * f i) := by
      simp_rw [key,mul_sum]
    _ = _ := by
      simp only [beta,dotProduct,mul_sum,sum_mul]
      conv_lhs => enter [2,a]; rw [sum_comm]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro c _
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sym {T : Mat K} (ht : T ∈ E d v) : Sym d v T := by
  intro B w u z
  obtain ⟨f,hf⟩ := entry d v ht w
  have he (p i) : beta d (second_product d v p B).val i = B.val.2 i * (p ⬝ᵥ point d v i) :=
    second_eval d v p i B
  unfold X
  rw [hf,hf]
  exact sum_congr rfl fun i _ => by rw [he,he]; ring

def Wide : Prop :=
  ∀ u : Vec 3 K, u ≠ 0 → ∀ y : Vec 3 K, y ≠ 0 →
    ∃ (B : ↥(Z d v)) (w : Vec 3 K), X d v u B w ∉ K ∙ y

theorem wide (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (high : 3 ≤ Module.finrank K (Z d v)) : Wide d v := by
  intro u hu y hy
  by_contra! h
  obtain ⟨j,hj⟩ := nonzero_coord hy
  let f : ↥(Z d v) →ₗ[K] Vec 3 K := {
    toFun B := (second_product d v u B).val j
    map_add' B C := by simp; rfl
    map_smul' t B := by simp; rfl }
  have is_zero : ∀ B, f B = 0 → B = 0 := by
    intro B hb
    have zero : (second_product d v u B).val = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro c
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (h B (Pi.single c 1))
      have hz : (X d v u B (Pi.single c 1)) j = 0 := by
        change f B ⬝ᵥ Pi.single c 1 = 0
        rw [hb,zero_dotProduct]
      rw [← ht,Pi.smul_apply,smul_eq_mul] at hz
      rw [zero_mulVec]
      exact ht.symm.trans (by rw [(mul_eq_zero.mp hz).resolve_right hj,zero_smul])
    apply second_zero d v cov hp hu
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v u B).val = 0
    rw [zero,map_zero]
  have inj : Function.Injective f := fun B C h => sub_eq_zero.mp (is_zero _ (by rw [map_sub,h,sub_self]))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have dim : Module.finrank K ↥(Z d v) = Module.finrank K (Vec 3 K) :=
    le_antisymm le (by simpa [Vec,Module.finrank_fintype_fun_eq_card] using high)
  have sur : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj]
    exact dim
  obtain ⟨k,hk⟩ := nonzero_coord hv
  obtain ⟨B,hB⟩ := sur (Pi.single k 1)
  have hz : f B ⬝ᵥ v = 0 := congrFun
    (show (second_product d v u B).val *ᵥ v = 0 from (second_product d v u B).property) j
  rw [hB,single_dotProduct,one_mul] at hz
  exact hk hz

/-- For nonzero u, all rows annihilating every X(u) are proportional. -/
theorem row_line (h : Wide d v) {u s t : Vec 3 K} (hu : u ≠ 0) (hs : s ≠ 0)
    (zs : ∀ B w, s ⬝ᵥ X d v u B w = 0) (zt : ∀ B w, t ⬝ᵥ X d v u B w = 0) :
    t ∈ K ∙ s := by
  obtain ⟨B,w,hx⟩ := h u hu s hs
  have nx : X d v u B w ≠ 0 := fun e => hx (e.symm ▸ Submodule.zero_mem _)
  obtain ⟨C,z,hy⟩ := h u hu _ nx
  obtain ⟨i,hi⟩ := nonzero_coord hs
  have hit : s ⬝ᵥ Pi.single i 1 ≠ 0 := by simpa using hi
  apply Extras.vector_in_line hs
  intro a ha
  obtain ⟨p,q,r,he⟩ := Internal.basis hit (zs B w) (zs C z) nx hy a
  rw [dotProduct_comm,he,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,zs,zs,smul_zero,smul_zero,add_zero,add_zero,smul_eq_mul] at ha
  rw [dotProduct_comm,he,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,zt,zt,(mul_eq_zero.mp ha).resolve_right hit,zero_smul,smul_zero,
    smul_zero,add_zero,add_zero]

def Singular (T : Mat K) : Prop := ∃ u : Vec 3 K, u ≠ 0 ∧ u ᵥ* T = 0

theorem one_row (h : Wide d v) {T : Mat K} (symm : Sym d v T)
    (sing : Singular T) {a : Vec 3 K} (ha : a ᵥ* T ≠ 0) (z : Vec 3 K) :
    z ᵥ* T ∈ K ∙ (a ᵥ* T) := by
  obtain ⟨u,hu,hzero⟩ := sing
  have kill (p : Vec 3 K) (B) (w) : (p ᵥ* T) ⬝ᵥ X d v u B w = 0 := by
    rw [← dotProduct_mulVec,symm,dotProduct_mulVec,hzero,zero_dotProduct]
  exact row_line d v h hu ha (kill a) (kill z)

theorem rank_one (h : Wide d v) {T : Mat K} (symm : Sym d v T)
    (sing : Singular T) (nonzero : T ≠ 0) :
    ∃ x s : Vec 3 K, x ≠ 0 ∧ s ≠ 0 ∧ T = vecMulVec x s := by
  have row_exists : ∃ i, T i ≠ 0 := by
    by_contra! hz
    exact nonzero (Matrix.ext fun i j => congrFun (hz i) j)
  obtain ⟨i,hi⟩ := row_exists
  have rows (j) : T j ∈ K ∙ T i := by
    have hxi : (Pi.single i 1) ᵥ* T ≠ 0 := by simpa using! hi
    simpa using! one_row d v h symm sing hxi (Pi.single j 1)
  choose x hx using fun j => Submodule.mem_span_singleton.mp (rows j)
  have eq : T = vecMulVec x (T i) :=
    Matrix.ext fun j k => congrFun (hx j).symm k
  exact ⟨x,T i,fun e => nonzero (by rw [eq,e]; simp),hi,eq⟩

/-- If all second-conductor products had a common left kernel row s,
their span in the six-dimensional test space would have dimension at most four. -/
def row_map (s : Vec 3 K) : ↥(evaluate v).ker →ₗ[K] Vec 3 K where
  toFun B := s ᵥ* B.val
  map_add' _ _ := vecMul_add _ _ _
  map_smul' _ _ := vecMul_smul _ _ _

lemma row_cost (hv : v ≠ 0) {s : Vec 3 K} (hs : s ≠ 0) :
    Module.finrank K (row_map v s).ker ≤ 4 := by
  have le : (Placement.row v).ker ≤ (row_map v s).range := by
    intro y hy
    have hy' : y ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans hy
    obtain ⟨j,hj⟩ := nonzero_coord hs
    let t := (s j)⁻¹ • Pi.single j 1
    have ht : s ⬝ᵥ t = 1 := by simp [t,dotProduct_smul,hj]
    refine ⟨⟨vecMulVec t y,?_⟩,?_⟩
    · change vecMulVec t y *ᵥ v = 0
      rw [Frame.outer_mulVec,hy',zero_smul]
    · change s ᵥ* vecMulVec t y = y
      rw [vecMul_vecMulVec,ht,one_smul]
  have h₀ := Submodule.finrank_mono le
  have h₁ := (Placement.row v).finrank_range_add_finrank_ker
  have h₂ := Submodule.finrank_le (Placement.row v).range
  have h₃ := (row_map v s).finrank_range_add_finrank_ker
  rw [six v hv] at h₃
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h₁
  rw [Module.finrank_self] at h₂
  omega

def Spanning : Prop := ∀ s : Vec 3 K, s ≠ 0 →
  ∃ u B w, s ⬝ᵥ X d v u B w ≠ 0

section
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
variable (d : SquareAlgorithm F r) (v : Vec 3 F)

theorem spanning (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (hs : Quadrics.Stable d v) (high : 2 ≤ Module.finrank F (Z d v)) : Spanning d v := by
  obtain ⟨B,hb,_⟩ := ZThree.vanishing d v ∅ (by simp; omega)
  obtain ⟨l,hl⟩ : ∃ l, B.val.2 l ≠ 0 := by
    by_contra! zero
    exact hb (second_zero d v cov hp hv B (fun i => by rw [zero,zero_mul]))
  obtain ⟨C,hc,hz⟩ := ZThree.vanishing d v {l} (by simpa)
  have bound := ZThree.pencil d v B C hs hp cov hc hl (hz l (mem_singleton_self _))
  intro s hn
  by_contra! h
  have kill (u) (D) : row_map v s (second_product d v u D) = 0 := by
    funext j
    have e := h u D (Pi.single j 1)
    unfold X at e
    rw [dotProduct_mulVec,dotProduct_single_one] at e
    exact e
  have le : (ZThree.product d v B C).range ≤ (row_map v s).ker := by
    rintro _ ⟨⟨u,w⟩,rfl⟩
    change row_map v s (second_product d v u B - second_product d v w C) = 0
    rw [map_sub,kill,kill,sub_zero]
  exact (by decide : ¬ 5 ≤ 4) (bound.trans ((Submodule.finrank_mono le).trans (row_cost v hv hn)))
end

end
end MatrixAlgebras.R017773.Joint

