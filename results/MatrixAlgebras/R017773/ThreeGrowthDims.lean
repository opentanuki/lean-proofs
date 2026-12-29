import MatrixAlgebras.R017773.ThreeGrowthFlat

/-! Local dimensions on a set of labels. The loss from projecting
the independent columns in a block is determined by its kernel. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
noncomputable section
variable {I : Type}
abbrev rowdim (M : Labels I) [Fintype I] := ∑ i, (M i).rank

def code (N : Labels I) : Sq →ₗ[ℂ] (I → ℂ) where
  toFun C i := ∑ a, ∑ b, N i a b * C b a
  map_add' x y := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' t x := by
    funext i
    simp [mul_sum,mul_left_comm]

def pile (H : Submodule ℂ (I → ℂ)) : Submodule ℂ (Box I) where
  carrier := {x | ∀ a : Fin 3, (fun i => x (i,a)) ∈ H}
  add_mem' hx hy a := H.add_mem (hx a) (hy a)
  smul_mem' t _ hx a := H.smul_mem t (hx a)
  zero_mem' _ := H.zero_mem

def grid (C : Fin 3 → Sq) : Cube := fun x => C x.1 x.2.2 x.2.1

lemma plain_eval (N : Labels I) (C : Fin 3 → Sq) (i : I) (a : Fin 3) :
    (plain N *ᵥ grid C) (i,a) = code N (C a) i := by
  simp [mulVec,dotProduct,Grid,Fintype.sum_prod_type,plain,grid,ite_mul,code]

lemma plain_range (N : Labels I) : (plain N).mulVecLin.range = pile (code N).range := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩ a
    let C : Fin 3 → Sq := fun b => of fun e c => t (b,c,e)
    exact ⟨C a,funext fun i => (plain_eval N C i a).symm⟩
  · intro h
    choose C hC using (show ∀ a, ∃ T, code N T = fun i => x (i,a) from h)
    exact ⟨grid C,funext fun i => (plain_eval N C i.1 i.2).trans (congrFun (hC i.2) i.1)⟩

lemma mixed_range [Fintype I] (M N : Labels I) :
    (mixed M N).mulVecLin.range = (pile (code N).range).map (block M) := by
  classical
  have eq : (diag M).mulVecLin = block M := by
    apply LinearMap.ext
    intro x
    rw [mulVecLin_apply,← toLin'_apply,diag,toLin'_toMatrix']
  rw [mixed_eq,mulVecLin_mul,eq,LinearMap.range_comp,plain_range]

lemma mixed_eval (M N : Labels I) (C : Fin 3 → Sq) (i : I) (a : Fin 3) :
    (mixed M N *ᵥ grid C) (i,a) =
      (M i *ᵥ fun b => code N (C b) i) a := by
  simp only [mulVec,dotProduct,Grid,Fintype.sum_prod_type,mixed,of_apply,grid,code,
    LinearMap.coe_mk,AddHom.coe_mk,mul_sum,mul_assoc]

lemma pile_dim [Fintype I] (H : Submodule ℂ (I → ℂ)) :
    Module.finrank ℂ (pile H) = 3 * Module.finrank ℂ H := by
  let eq : ↥(pile H) ≃ₗ[ℂ] (Fin 3 → ↥H) :=
    { toFun := fun x a => ⟨fun i => x.val (i,a), x.property a⟩
      invFun := fun y => ⟨fun i => (y i.2).val i.1, fun a => (y a).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [eq.finrank_eq,Module.finrank_pi_fintype]
  simp

variable [Fintype I]

lemma block_nullity (M : Labels I) :
    Module.finrank ℂ (block M).ker + rowdim M = 3 * Fintype.card I := by
  let eq : ↥(block M).ker ≃ₗ[ℂ] ((i : I) → ↥(M i).mulVecLin.ker) :=
    { toFun := fun x i =>
        ⟨fun a => x.val (i,a),funext fun a =>
          congrFun (show block M x.val = 0 from x.property) (i,a)⟩
      invFun := fun y =>
        ⟨fun i => (y i.1).val i.2,funext fun i =>
          congrFun (show (M i.1).mulVecLin (y i.1).val = 0 from (y i.1).property) i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [eq.finrank_eq,Module.finrank_pi_fintype,rowdim,← sum_add_distrib]
  have h (i : I) : Module.finrank ℂ (M i).mulVecLin.ker + (M i).rank = 3 := by
    rw [add_comm,Matrix.rank,LinearMap.finrank_range_add_finrank_ker]
    simp
  simp [h,mul_comm]

lemma block_dim (M : Labels I) :
    Module.finrank ℂ (block M).range = rowdim M := by
  have a := block_nullity M
  have b := (block M).finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ (Box I) = 3 * Fintype.card I by simp [Box,mul_comm]] at b
  exact Nat.add_right_cancel (b.trans ((add_comm ..).trans a).symm)

lemma dim_le (M N : Labels I) : dim M N ≤ rowdim M := by
  rw [dim, Matrix.rank,mixed_range,← block_dim]
  exact Submodule.finrank_mono (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)

abbrev amount (N : Labels I) := Module.finrank ℂ (code N).range

def loss (M N : Labels I) := (block M).ker ⊓ pile (code N).range

abbrev drop (M N : Labels I) := Module.finrank ℂ (loss M N)

lemma dim_formula (M N : Labels I) :
    dim M N + drop M N = 3 * amount N := by
  rw [dim,Matrix.rank,mixed_range,drop,loss,inf_comm, map_dim,pile_dim]

@[simp] lemma rowdim_tr (M : Labels I) : rowdim (tr M) = rowdim M := by
  simp [tr,rowdim]

end
end MatrixAlgebras.R017773.ThreeGrowth
