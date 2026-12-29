import MatrixAlgebras.R017773.ThreeGrowthWords

/-! Forward and reverse flattening estimates. We work directly with
the three coordinates of each label, retaining its kernel. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
noncomputable section
abbrev Sq := Mat ℂ
abbrev Labels (I : Type) := I → Sq
abbrev Box (I : Type) := I × Fin 3 → ℂ
abbrev Cube := Grid 3 3 3 → ℂ
variable {I : Type}

def tr (M : Labels I) : Labels I := fun i => (M i)ᵀ

@[simp] lemma tr_tr (M : Labels I) : tr (tr M) = M := by
  funext i
  exact transpose_transpose _

def mixed (M N : Labels I) : Matrix (I × Fin 3) (Grid 3 3 3) ℂ :=
  of fun i x => M i.1 i.2 x.1 * N i.1 x.2.1 x.2.2

def plain (N : Labels I) : Matrix (I × Fin 3) (Grid 3 3 3) ℂ :=
  of fun i x => if i.2 = x.1 then N i.1 x.2.1 x.2.2 else 0

abbrev dim (M N : Labels I) := (mixed M N).rank

def block (M : Labels I) : Box I →ₗ[ℂ] Box I where
  toFun x i := (M i.1 *ᵥ (fun a => x (i.1,a))) i.2
  map_add' x y := by
    funext ⟨i,b⟩
    exact congrFun (mulVec_add (M i) (fun a => x (i,a)) (fun a => y (i,a))) b
  map_smul' t x := by
    funext ⟨i,b⟩
    exact congrFun (mulVec_smul (M i) t (fun a => x (i,a))) b

section
variable [Fintype I] [DecidableEq I]
def diag (M : Labels I) : Matrix (I × Fin 3) (I × Fin 3) ℂ :=
  LinearMap.toMatrix' (block M)

lemma diag_apply (M : Labels I) (i j : I) (a b : Fin 3) :
    diag M (i,a) (j,b) = if i = j then M i a b else 0 := by
  rw [diag,LinearMap.toMatrix'_apply]
  by_cases h : i = j
  · subst j
    simp [block,mulVec,dotProduct,Pi.single_apply]
  · simp [block,mulVec,dotProduct,h]

lemma transpose_diag (M : Labels I) : (diag M)ᵀ = diag (tr M) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j <;> simp [diag_apply,tr,h,eq_comm]

lemma mixed_eq (M N : Labels I) : mixed M N = diag M * plain N := by
  ext ⟨i,a⟩ ⟨c,b,e⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,plain,diag_apply,mixed,ite_mul,mul_ite]

lemma block_bound (M : Labels I) : (diag M).rank ≤ ∑ i, (M i).rank := by
  have eq : (diag M).mulVecLin = block M := by
    apply LinearMap.ext
    intro x
    rw [mulVecLin_apply,← toLin'_apply,diag,toLin'_toMatrix']
  unfold Matrix.rank
  rw [eq]
  let L := LinearMap.pi fun i : I => ((M i).mulVecLin.comp
    (LinearMap.pi fun a : Fin 3 => (LinearMap.proj (i,a) : Box I →ₗ[ℂ] ℂ))).rangeRestrict
  have le : L.ker ≤ (block M).ker := by
    intro x hx
    have h : L x = 0 := hx
    exact funext fun i => congrFun (congrArg Subtype.val (congrFun h i.1)) i.2
  have dk := Submodule.finrank_mono le
  have q := (block M).finrank_range_add_finrank_ker
  have q' := L.finrank_range_add_finrank_ker
  have bound := L.range.finrank_le
  rw [Module.finrank_pi_fintype] at bound
  have basis : Module.finrank ℂ L.range ≤ ∑ i, (M i).rank := by
    refine bound.trans (sum_le_sum fun i _ => ?_)
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  refine le_trans ?_ basis
  apply Nat.le_of_add_le_add_right (b := Module.finrank ℂ (block M).ker)
  rw [q]
  exact le_trans q'.ge (Nat.add_le_add_left dk _)

end

lemma map_dim {A B : Type} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B] (f : A →ₗ[ℂ] B) (E : Submodule ℂ A) :
    Module.finrank ℂ (E.map f) + Module.finrank ℂ (E ⊓ f.ker : Submodule ℂ A) =
      Module.finrank ℂ E := by
  have q := (f.comp E.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype] at q
  have k : (E ⊓ f.ker : Submodule ℂ A) = ((f.comp E.subtype).ker).map E.subtype := by
    ext x
    constructor
    · intro h
      exact ⟨⟨x,h.1⟩,h.2,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
  rw [k]
  have l := LinearMap.finrank_range_of_inj
    (show Function.Injective (E.subtype.comp (f.comp E.subtype).ker.subtype) from
      E.subtype_injective.comp (Submodule.subtype_injective _))
  rw [LinearMap.range_comp,Submodule.range_subtype] at l
  rwa [l]

lemma triple_rank {i j k l : Type} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    (A : Matrix i j ℂ) (B : Matrix j k ℂ) (C : Matrix k l ℂ) :
    (A * B).rank + (B * C).rank ≤ B.rank + (A * (B * C)).rank := by
  have le : (B * C).mulVecLin.range ≤ B.mulVecLin.range := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have q := map_dim A.mulVecLin B.mulVecLin.range
  have r := map_dim A.mulVecLin (B * C).mulVecLin.range
  have sub := Submodule.finrank_mono (inf_le_inf_left A.mulVecLin.ker le)
  rw [inf_comm A.mulVecLin.ker,inf_comm A.mulVecLin.ker] at sub
  unfold Matrix.rank
  rw [mulVecLin_mul A B,mulVecLin_mul A (B * C),LinearMap.range_comp,LinearMap.range_comp]
  omega

variable (d : SquareAlgorithm ℂ 21)

def back : Matrix (Grid 3 3 3) (Idx × Fin 3) ℂ :=
  of fun y i => if i.2 = y.2.1 then W d i.1 y.2.2 y.1 else 0

theorem direct_identity : back d * mixed (tr (U d)) (V d) = 1 := by
  ext ⟨f,b,g⟩ ⟨a,c,e⟩
  have h := d.coefficients (finProdFinEquiv (a,b)) (finProdFinEquiv (c,e))
    (finProdFinEquiv (f,g))
  rw [Tensor.matMul_apply] at h
  calc
    _ = ∑ i, U d i a b * V d i c e * W d i g f := by
      simp [Matrix.mul_apply,Fintype.sum_prod_type,back,mixed,tr,mul_comm]
    _ = if a = f ∧ b = c ∧ e = g then 1 else 0 := h.symm
    _ = _ := by simp [Matrix.one_apply,eq_comm]

theorem direct : 27 ≤ dim (tr (U d)) (V d) := by
  have q := rank_mul_le_right (back d) (mixed (tr (U d)) (V d))
  rw [direct_identity,Matrix.rank_one,card_grid] at q
  exact q

theorem other_direct : 27 ≤ dim (U d) (W d) := by
  let A : Matrix (Grid 3 3 3) (Idx × Fin 3) ℂ :=
    of fun y i => if i.2 = y.2.2 then V d i.1 y.1 y.2.1 else 0
  have eq : A * mixed (U d) (W d) = 1 := by
    ext ⟨c,e,a⟩ ⟨b,g,f⟩
    have h := d.coefficients (finProdFinEquiv (a,b)) (finProdFinEquiv (c,e))
      (finProdFinEquiv (f,g))
    rw [Tensor.matMul_apply] at h
    calc
      _ = ∑ i, U d i a b * V d i c e * W d i g f := by
        simp [Matrix.mul_apply,Fintype.sum_prod_type,A,mixed,ite_mul,mul_comm,mul_assoc,mul_left_comm]
      _ = if a = f ∧ b = c ∧ e = g then 1 else 0 := h.symm
      _ = _ := by simp [Matrix.one_apply,eq_comm,and_comm,and_assoc]
  have q := rank_mul_le_right A (mixed (U d) (W d))
  rw [eq,Matrix.rank_one,card_grid] at q
  exact q

theorem reverse_matrix : ((plain (W d))ᵀ * mixed (U d) (V d)).rank ≤ 3 := by
  let A : Matrix (Grid 3 3 3) (Fin 3) ℂ :=
    of fun x i => if x.1 = x.2.2 ∧ i = x.2.1 then 1 else 0
  let B : Matrix (Fin 3) (Grid 3 3 3) ℂ :=
    of fun i x => if x.1 = x.2.1 ∧ i = x.2.2 then 1 else 0
  have eq : (plain (W d))ᵀ * mixed (U d) (V d) = A * B := by
    ext ⟨a,g,f⟩ ⟨b,c,e⟩
    have h := d.coefficients (finProdFinEquiv (a,b)) (finProdFinEquiv (c,e))
      (finProdFinEquiv (f,g))
    rw [Tensor.matMul_apply] at h
    calc
      _ = ∑ i, U d i a b * V d i c e * W d i g f := by
        simp [Matrix.mul_apply,Fintype.sum_prod_type,plain,mixed,mul_comm]
      _ = if a = f ∧ b = c ∧ e = g then 1 else 0 := h.symm
      _ = _ := by
        by_cases h1 : a = f <;> by_cases h2 : b = c <;>
          simp [Matrix.mul_apply,A,B,h1,h2,eq_comm]
  rw [eq]
  exact (rank_mul_le_left A B).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin _))

theorem reverse_bound :
    dim (U d) (V d) + dim (tr (U d)) (W d) ≤ (∑ i, (U d i).rank) + 3 := by
  have h := triple_rank (plain (W d))ᵀ (diag (U d)) (plain (V d))
  rw [← mixed_eq,← rank_transpose ((plain (W d))ᵀ * diag (U d)),
      transpose_mul,transpose_transpose,transpose_diag,← mixed_eq,add_comm] at h
  exact h.trans (Nat.add_le_add (block_bound _) (reverse_matrix d))

end
end MatrixAlgebras.R017773.ThreeGrowth
