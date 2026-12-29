import MatrixAlgebras.R017773.PartialCounts
/-! One linear equation cuts out the test hyperplane. -/
namespace MatrixAlgebras.R017773.Rect.Model
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence
set_option Elab.async false
noncomputable section
variable {K ι T : Type*} [Field K] [Fintype ι]
variable [AddCommGroup T] [Module K T]
variable (P : Model K ι T 3)

def coord (f : Vec 3 K →ₗ[K] K) : Vec 3 K := fun j => f (Pi.single j 1)

lemma coord_apply (f : Vec 3 K →ₗ[K] K) (s : Vec 3 K) :
    s ⬝ᵥ coord f = f s := by
  have e : (∑ j, s j • (Pi.single j 1 : Vec 3 K)) = s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg f e
  simpa [dotProduct,coord,map_sum] using h

abbrev Eqn (K : Type*) [Field K] := M K 2 3 →ₗ[K] K

def normal (L : Eqn K) : Vec 2 K →ₗ[K] Vec 3 K where
  toFun a := coord (L.comp (outerMap a))
  map_add' a b := by funext j; simp [coord,outerMap,add_vecMulVec]
  map_smul' t a := by funext j; simp [coord,outerMap,smul_vecMulVec]

lemma normal_apply (L : Eqn K) (a : Vec 2 K) (s : Vec 3 K) :
    s ⬝ᵥ normal L a = L (vecMulVec a s) :=
  coord_apply (L.comp (outerMap a)) s

lemma by_cols {n : ℕ} (A : M K n 3) :
    A = ∑ j, vecMulVec (A *ᵥ Pi.single j 1) (Pi.single j 1) := by
  ext i b
  simp [Matrix.sum_apply,Pi.single_apply,vecMulVec_apply,col]

lemma normal_ne {L : Eqn K} (hl : L ≠ 0) : ∃ b, normal L b ≠ 0 := by
  by_contra! h
  apply hl
  apply LinearMap.ext
  intro C
  rw [by_cols C,map_sum]
  exact sum_eq_zero fun i _ => by rw [← normal_apply,h,dotProduct_zero]

lemma annihilator [Module.Finite K T] (h : Module.finrank K T = 5) :
    ∃ L : Eqn K, L ≠ 0 ∧ P.test.range = L.ker := by
  have u : Module.finrank K (M K 2 3) = 6 := by simp [M,Module.finrank_matrix]
  have r : Module.finrank K P.test.range = 5 := (LinearMap.finrank_range_of_inj P.inj).trans h
  obtain ⟨L,hl,sub⟩ := P.test.range.exists_le_ker_of_lt_top (by
    apply lt_top_iff_ne_top.mpr
    intro e
    rw [e,finrank_top,u] at r
    omega)
  refine ⟨L,hl, Submodule.eq_of_le_of_finrank_le sub ?_⟩
  have n := L.finrank_range_add_finrank_ker
  have p : 0 < Module.finrank K L.range := Nat.pos_of_ne_zero fun h0 =>
    hl (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  omega

lemma col_test {L : Eqn K} (e : P.test.range = L.ker) (a : Vec 2 K)
    {s : Vec 3 K} (hs : s ⬝ᵥ normal L a = 0) : ∃ C, P.test C = vecMulVec a s := by
  change vecMulVec a s ∈ P.test.range
  rw [e,LinearMap.mem_ker,← normal_apply]
  exact hs

lemma cover_test {L : Eqn K} (e : P.test.range = L.ker) {a u : Vec 2 K}
    (na : normal L a ≠ 0) (nu : u ≠ 0) (ua : u ⬝ᵥ a = 0) (s : Vec 3 K) :
    ∃ C, u ᵥ* P.test C = s := by
  obtain ⟨j,hj⟩ := nonzero_coord nu
  let b := (u j)⁻¹ • (Pi.single j 1 : Vec 2 K)
  have ub : u ⬝ᵥ b = 1 := by
    unfold b
    rw [dotProduct_smul,dotProduct_single,smul_eq_mul,mul_one,inv_mul_cancel₀ hj]
  obtain ⟨q,hq⟩ := Joint.normalize na
  let t := s ⬝ᵥ normal L b
  have mem : vecMulVec b s - t • vecMulVec a q ∈ P.test.range := by
    rw [e,LinearMap.mem_ker,map_sub,map_smul,← normal_apply,← normal_apply,hq,smul_eq_mul,
      mul_one,sub_self]
  obtain ⟨C,hC⟩ := mem
  refine ⟨C,?_⟩
  rw [hC,vecMul_sub,vecMul_smul,vecMul_vecMulVec,vecMul_vecMulVec,ua,ub,one_smul,zero_smul,
    smul_zero,sub_zero]

def opp (a : Vec 2 K) : Vec 2 K := ![-a 1,a 0]

lemma opp_dot (a : Vec 2 K) : opp a ⬝ᵥ a = 0 := by
  simp [opp,dotProduct,Fin.sum_univ_two]
  ring

lemma opp_ne {a : Vec 2 K} (h : a ≠ 0) : opp a ≠ 0 := by
  intro e
  apply h
  funext i
  fin_cases i
  · exact congrFun e 1
  · simpa [opp] using congrFun e 0

lemma opp_line {a b : Vec 2 K} (h : a ≠ 0) (e : opp a ⬝ᵥ b = 0) : b ∈ K ∙ a := by
  simp [opp,dotProduct,Fin.sum_univ_two] at e
  obtain ⟨i,hi⟩ := nonzero_coord h
  apply Submodule.mem_span_singleton.mpr
  refine ⟨b i / a i, ?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi]
  fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination e | linear_combination -e

def rowU (u : Vec 2 K) (i : P.active) : Vec 3 K := u ᵥ* P.U i.val

lemma contraction (u : Vec 2 K) (z : Vec 3 K) (B : Mat K) (C : T) :
    (∑ i : P.active, (P.rowU u i ⬝ᵥ z) * P.β i.val B * P.γ i.val C) =
      (u ᵥ* P.test C) ⬝ᵥ (B *ᵥ z) := by
  simp only [rowU,← Matrix.dotProduct_mulVec]
  simp only [dotProduct,sum_mul,← P.reduced,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma dot_zero {s : Vec 3 K} (h : ∀ z, s ⬝ᵥ z = 0) : s = 0 := by
  funext j
  simpa using h (Pi.single j 1)

lemma outer_zero {s : Vec 3 K} {a : Vec 2 K} (na : a ≠ 0)
    {C : T} (hc : P.test C = vecMulVec a s)
    {B : Mat K} (all : ∀ i : P.active, P.β i.val B = 0 ∨ P.γ i.val C = 0)
    (z : Vec 3 K) : s ⬝ᵥ (B *ᵥ z) = 0 := by
  obtain ⟨j,hj⟩ := nonzero_coord na
  have h := P.reduced j z B C
  rw [sum_eq_zero,hc,outer,Pi.smul_apply,smul_eq_mul] at h
  · exact (mul_eq_zero.mp h.symm).resolve_right hj
  · intro i _
    rcases all i with e|e <;> rw [e] <;> ring

end
end MatrixAlgebras.R017773.Rect.Model

