import MatrixAlgebras.R017773.Quadrics

/-!
Every two-dimensional second-conductor pencil has product dimension
at least five. In particular the second conductor has dimension at
most three. The proof applies to a generic projection over the
complex numbers and over complete nontrivially normed fields of
characteristic zero.
-/

namespace MatrixAlgebras.R017773.ZThree
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Quadrics
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def label (i : Fin r) : ↥(Z d v) →ₗ[K] K where
  toFun B := B.val.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vanishing (I : Support r) (small : I.card < Module.finrank K (Z d v)) :
    ∃ B : ↥(Z d v), B ≠ 0 ∧ ∀ i ∈ I, B.val.2 i = 0 := by
  by_contra h
  have inj (B) (hb : ∀ i ∈ I, label d v i B = 0) : B = 0 := by_contra fun hn => h ⟨B,hn,hb⟩
  obtain ⟨S,sub,hS,_⟩ := exists_eval_basis_in (M := ↥(Z d v)) (F := K) I _ inj
  exact small.not_ge (hS.symm.le.trans (card_le_card sub))

/-- A relation between the products of two conductor words. -/
def Rel (B C : ↥(Z d v)) (u w : Vec 3 K) : Prop :=
  ∀ i, B.val.2 i * (u ⬝ᵥ point d v i) = C.val.2 i * (w ⬝ᵥ point d v i)

variable (B C : ↥(Z d v))

def product : (Vec 3 K × Vec 3 K) →ₗ[K] ↥(evaluate v).ker where
  toFun x := second_product d v x.1 B - second_product d v x.2 C
  map_add' x y := by simp [second_product,add_smul,sum_add_distrib]; abel
  map_smul' c x := by simp [second_product,Finset.smul_sum,mul_smul,smul_sub]

lemma rel_of_zero {u w : Vec 3 K} (hz : product d v B C (u,w) = 0) : Rel d v B C u w := by
  intro i
  rw [← second_eval,← second_eval]
  exact congrArg (sample d v i) (sub_eq_zero.mp hz)

theorem relation (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v) (hn : C ≠ 0)
    (small : Module.finrank K (product d v B C).range ≤ 4) (k : Fin 3) :
    ∃ u w : Vec 3 K, u ≠ 0 ∧ u k = 0 ∧ Rel d v B C u w := by
  let p := product d v B C
  let f : ↥p.ker →ₗ[K] K := (LinearMap.proj k).comp
    ((LinearMap.fst K (Vec 3 K) (Vec 3 K)).comp p.ker.subtype)
  have nh : ¬ Function.Injective f := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    have eq := p.finrank_range_add_finrank_ker
    rw [show Module.finrank K (Vec 3 K × Vec 3 K) = 6 by simp [Vec,Module.finrank_prod]] at eq
    rw [Module.finrank_self] at le
    change Module.finrank K p.range ≤ 4 at small
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at nh
  push Not at nh
  obtain ⟨⟨⟨u,w⟩,hw⟩,h₀,hne⟩ := nh
  have h := rel_of_zero d v B C hw
  refine ⟨u,w,?_,h₀,h⟩
  intro hu
  have nz : w ≠ 0 := fun e => hne (Subtype.ext (Prod.ext hu e))
  exact hn (second_zero d v cov hp nz C (fun i => by rw [← h,hu,zero_dotProduct,mul_zero]))

variable [CompleteSpace K] [CharZero K]

theorem pencil (hs : Stable d v) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (hc : C ≠ 0) {l : Fin r} (hb : B.val.2 l ≠ 0) (hz : C.val.2 l = 0) :
    5 ≤ Module.finrank K (product d v B C).range := by
  by_contra! h
  obtain ⟨u,w,hu,_,r₁⟩ := relation d v B C hp cov hc (by omega) 0
  obtain ⟨k,hk⟩ := nonzero_coord hu
  obtain ⟨a,b,ha,hak,r₂⟩ := relation d v B C hp cov hc (by omega) k
  let T := vecMulVec u b - vecMulVec a w
  have on (i) (hi : B.val.2 i ≠ 0) : form T (point d v i) (point d v i) = 0 := by
    unfold T form
    rw [sub_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_sub,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm _ u,dotProduct_comm _ a]
    apply mul_left_cancel₀ hi
    rw [mul_zero,mul_sub,← mul_assoc,mul_comm (B.val.2 i),mul_assoc,r₁]
    rw [← mul_assoc (B.val.2 i),mul_comm (B.val.2 i),mul_assoc,r₂]
    ring
  have bn : B ≠ 0 := fun e => hb (by rw [e]; rfl)
  have alt := no_conic d v hs hp cov B bn T on
  have bk : b k = 0 := by
    have h₀ := alt k k
    simp only [T,Matrix.sub_apply,vecMulVec_apply,hak,zero_mul,sub_zero,← two_mul] at h₀
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left two_ne_zero)).resolve_left hk
  have prop : ∀ j, u k * b j = a j * w k := by
    intro j
    have h₁ := alt k j
    simp only [T,Matrix.sub_apply,vecMulVec_apply,hak,bk,zero_mul,mul_zero,sub_zero,zero_sub,
      ← sub_eq_add_neg,sub_eq_zero] at h₁
    exact h₁
  have scaled : u k • b = w k • a := by
    funext j
    exact (prop j).trans (mul_comm _ _)
  have dep : u k • B - w k • C = 0 := by
    apply second_zero d v cov hp ha
    intro i
    change (u k * B.val.2 i - w k * C.val.2 i) * (a ⬝ᵥ point d v i) = 0
    rw [sub_mul,mul_assoc,r₂,← mul_assoc,mul_comm (u k),mul_assoc,← smul_eq_mul (u k),
      ← smul_dotProduct,scaled,smul_dotProduct,smul_eq_mul]
    ring
  have he := congrArg (label d v l) dep
  change u k * B.val.2 l - w k * C.val.2 l = 0 at he
  rw [hz,mul_zero,sub_zero] at he
  exact mul_ne_zero hk hb he

theorem upper (hs : Stable d v) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) : Module.finrank K (Z d v) ≤ 3 := by
  by_contra! high
  have inj (B : ↥(evaluate v).ker) (h : ∀ i ∈ univ, sample d v i B = 0) : B = 0 :=
    Subtype.ext (cov v hv _ (fun i _ => h i (mem_univ _)))
  obtain ⟨S,_,hS,e,he⟩ := exists_eval_basis_in _ _ inj
  rw [six v hv] at hS
  have det (B : ↥(evaluate v).ker) (h : ∀ i ∈ S, sample d v i B = 0) : B = 0 := by
    apply e.injective
    rw [map_zero]
    funext i
    rw [he]
    exact h _ i.property
  obtain ⟨I,sub,hI⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
  obtain ⟨B,hb,bi⟩ := vanishing d v I (by omega)
  obtain ⟨l,hl⟩ : ∃ l, B.val.2 l ≠ 0 := by
    by_contra! zero
    exact hb (second_zero d v cov hp hv B (fun i => by rw [zero,zero_mul]))
  have nl : l ∉ I := fun h => hl (bi l h)
  obtain ⟨C,hc,ci⟩ := vanishing d v (insert l I) (by rw [card_insert_of_notMem nl]; omega)
  have large := pencil d v B C hs hp cov hc hl (ci l (mem_insert_self _ _))
  let P := (product d v B C).range
  let f := fun i => (sample d v i).comp P.subtype
  have inj' (T : ↥P) (h : ∀ i ∈ S \ I, f i T = 0) : T = 0 := by
    apply Subtype.ext
    apply det
    intro i hi
    by_cases inside : i ∈ I
    · obtain ⟨⟨u,w⟩,eq⟩ := T.property
      rw [← eq]
      change sample d v i (second_product d v u B - second_product d v w C) = 0
      rw [map_sub,second_eval,second_eval,bi i inside,ci i (mem_insert_of_mem inside)]
      ring
    · exact h i (mem_sdiff.mpr ⟨hi,inside⟩)
  obtain ⟨_,small,count,_⟩ := exists_eval_basis_in (M := ↥P) (F := K) _ f inj'
  have le := card_le_card small
  rw [count,card_sdiff_of_subset sub,hS,hI] at le
  exact (show ¬ (5 ≤ 6 - 2 : Prop) by decide) (large.trans le)

end
end MatrixAlgebras.R017773.ZThree

