import MatrixAlgebras.R017773.Alternatives

/-!
A two-dimensional projection bound for rectangular multiplication.
The output tests are permitted to be a proper subspace. We use
an arbitrary finite label type so that substitution arguments can
work without choosing an enumeration.
-/
namespace MatrixAlgebras.R017773.Rect
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split
set_option Elab.async false
noncomputable section

abbrev M (K : Type*) (n p : ℕ) := Matrix (Fin n) (Fin p) K
variable {K ι T : Type*} [Field K] [Fintype ι] {m : ℕ}
variable [AddCommGroup T] [Module K T]

structure Model (K ι T : Type*) [Field K] [Fintype ι] [AddCommGroup T] [Module K T]
    (m : ℕ) where
  U : ι → M K 2 m
  β : ι → M K 3 m →ₗ[K] K
  γ : ι → T →ₗ[K] K
  test : T →ₗ[K] M K 2 3
  inj : Function.Injective test
  full : ∀ B, (∀ C, ∀ z, test C *ᵥ (B *ᵥ z) = 0) → B = (0 : M K 3 m)
  eval : ∀ (a : Fin 2) (z : Vec m K) (B : M K 3 m) (C : T),
    ∑ i, (U i *ᵥ z) a * β i B * γ i C = (test C *ᵥ (B *ᵥ z)) a

lemma outer {a b : ℕ} (x : Vec a K) (y z : Vec b K) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  funext i
  simp only [vecMulVec,Matrix.mulVec,dotProduct,of_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

namespace Model
variable (P : Model K ι T m)

def active : Finset ι := by
  classical
  exact univ.filter fun i => P.U i ≠ 0

lemma active_iff (i) : i ∈ P.active ↔ P.U i ≠ 0 := by
  classical
  simp [active]

lemma reduced (a : Fin 2) (z : Vec m K) (B : M K 3 m) (C : T) :
    ∑ i : P.active, (P.U i.val *ᵥ z) a * P.β i.val B * P.γ i.val C =
      (P.test C *ᵥ (B *ᵥ z)) a := by
  rw [sum_coe_sort P.active (fun i => (P.U i *ᵥ z) a * P.β i B * P.γ i C),← P.eval]
  exact sum_subset (subset_univ _) (fun i _ hi => by
    simp [not_ne_iff.mp (fun h => hi ((P.active_iff i).mpr h))])

lemma detect [NeZero m] {C : T} (zero : ∀ i : P.active, P.γ i.val C = 0) : C = 0 := by
  apply P.inj
  rw [map_zero]
  ext a b
  have h := P.reduced a (Pi.single 0 1) (vecMulVec (Pi.single b 1) (Pi.single 0 1)) C
  rw [outer,single_dotProduct,Pi.single_eq_same,mul_one,one_smul] at h
  simpa [zero,mulVec_single] using h.symm

lemma beta_detect {B : M K 3 m} (zero : ∀ i : P.active, P.β i.val B = 0) : B = 0 := by
  apply P.full
  intro C z
  funext a
  rw [← P.reduced]
  simp [zero]

structure Projection where
  v : Vec m K
  u : Vec 2 K
  hv : v ≠ 0
  clean : ∀ i : P.active, u ⬝ᵥ (P.U i.val *ᵥ v) ≠ 0

lemma projection [Infinite K] [NeZero m] : Nonempty P.Projection := by
  let f : Option ↥P.active → Submodule K (Vec m K)
    | none => ⊥
    | some i => (P.U i.val).mulVecLin.ker
  have h (j) : f j ≠ ⊤ := by
    cases j with
    | none => exact bot_ne_top
    | some i =>
      intro he
      apply (P.active_iff i.val).mp i.property
      apply Matrix.ext_of_mulVec_single
      intro k
      rw [zero_mulVec]
      exact show Pi.single k (1 : K) ∈ f (some i) by rw [he]; exact Submodule.mem_top
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top f h
  let g := fun i : P.active => (P.U i.val *ᵥ v)
  let l (i : P.active) : Vec 2 K →ₗ[K] K := {
    toFun u := u ⬝ᵥ g i
    map_add' u w := add_dotProduct _ _ _
    map_smul' t u := smul_dotProduct _ _ _ }
  have hh (i) : (l i).ker ≠ ⊤ := by
    intro he
    apply hv (some i)
    change g i = 0
    funext a
    have hz : Pi.single a (1 : K) ⬝ᵥ g i = 0 :=
      show Pi.single a 1 ∈ (l i).ker by rw [he]; exact Submodule.mem_top
    simpa using hz
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => (l i).ker) hh
  exact ⟨⟨v,u,fun hz => hv none (hz ▸ Submodule.zero_mem _),hu⟩⟩
end Model

namespace Model.Projection
variable {P : Model K ι T m} (Q : P.Projection)

abbrev X (P : Model K ι T m) := ↥P.active → K

def p (i : P.active) := P.U i.val *ᵥ Q.v

def first : (Fin 2 → T) →ₗ[K] X P where
  toFun C i := Q.p i 0 * P.γ i.val (C 1) - Q.p i 1 * P.γ i.val (C 0)
  map_add' C D := by funext i; simp; ring
  map_smul' t C := by funext i; simp; ring

abbrev D := Q.first.ker

def eval : M K 3 m →ₗ[K] Vec 3 K where
  toFun B := B *ᵥ Q.v
  map_add' _ _ := add_mulVec _ _ _
  map_smul' _ _ := smul_mulVec _ _ _

def pair : ↥Q.eval.ker →ₗ[K] Module.Dual K (X P) where
  toFun B :=
    {toFun := fun x => ∑ i : P.active, x i * P.β i.val B.val
     map_add' x y := by simp [add_mul,sum_add_distrib]
     map_smul' t x := by simp [mul_sum,mul_assoc]}
  map_add' B L := by ext; simp [mul_add,sum_add_distrib]
  map_smul' t B := by
    apply LinearMap.ext
    intro x
    change (∑ i : P.active, x i * P.β i.val (t • B : ↥Q.eval.ker).val) =
      t * ∑ i : P.active, x i * P.β i.val B.val
    simp only [Submodule.coe_smul,map_smul,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma pair_inj : Function.Injective Q.pair := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro B hb
  apply Subtype.ext
  apply P.beta_detect
  intro i
  classical
  have h : (∑ j : P.active, (Pi.single i 1 : X P) j * P.β j.val B.val) = 0 :=
    congrArg (fun f : Module.Dual K (X P) => f (Pi.single i 1)) hb
  simpa [Pi.single_apply] using h

lemma perpendicular : Q.pair.range ≤ Q.first.range.dualAnnihilator := by
  rintro _ ⟨B,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨C,rfl⟩
  have h (a b : Fin 2) : (∑ i : P.active, Q.p i a * P.β i.val B.val * P.γ i.val (C b)) = 0 := by
    unfold p
    rw [P.reduced,show B.val *ᵥ Q.v = 0 from B.property,mulVec_zero]
    rfl
  change (∑ i : P.active, (Q.p i 0 * P.γ i.val (C 1) - Q.p i 1 * P.γ i.val (C 0)) *
    P.β i.val B.val) = 0
  rw [← sub_zero (0 : K)]
  conv_rhs => lhs; rw [← h 0 1]
  conv_rhs => rhs; rw [← h 1 0]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable [Module.Finite K T]
lemma first_bound :
    2 * Module.finrank K T + 3 * m ≤ P.active.card + Module.finrank K Q.D + 3 := by
  have h := Submodule.finrank_mono Q.perpendicular
  rw [LinearMap.finrank_range_of_inj Q.pair_inj] at h
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq Q.first.range
  have hd := Q.first.finrank_range_add_finrank_ker
  have hf := Q.eval.finrank_range_add_finrank_ker
  have hg := Submodule.finrank_le Q.eval.range
  rw [show Module.finrank K (X P) = P.active.card by simp [X]] at he
  rw [Module.finrank_pi_fintype,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hd
  rw [Module.finrank_matrix,Fintype.card_fin,Fintype.card_fin,Module.finrank_self] at hf
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hg
  unfold D
  omega

end Model.Projection

end
end MatrixAlgebras.R017773.Rect
