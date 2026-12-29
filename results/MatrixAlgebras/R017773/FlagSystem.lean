import MatrixAlgebras.R017773.FlagRelation
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

omit [CompleteSpace K] [CharZero K] in
lemma split (D : Direction d v) (R : Relation d v) (p : Fin 3 → Vec 3 K) :
    ∃ x y, (∀ B : ↥(Z d v), X d v x B R.z + X d v y B R.w =
      ∑ a, (B.val.1 a).val *ᵥ p a) ∧
      (∀ k, R.l ⬝ᵥ p k = 0 → x k = 0) ∧
      (x = 0 → y = 0 → ∀ a, p a ∈ K ∙ v) := by
  choose x t y he using fun a => Internal.basis R.hz R.lv R.lw D.nv R.nw (p a)
  refine ⟨x,y,?_,?_,?_⟩
  · intro B
    have zeros (a : Fin 3) : (B.val.1 a).val *ᵥ v = 0 := (B.val.1 a).property
    change (∑ a, x a • B.val.1 a : ↥(evaluate v).ker).val *ᵥ R.z +
      (∑ a, y a • B.val.1 a : ↥(evaluate v).ker).val *ᵥ R.w = _
    rw [Submodule.coe_sum,Submodule.coe_sum,Matrix.sum_mulVec,Matrix.sum_mulVec,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [he]
    simp only [mulVec_add,mulVec_smul,zeros,smul_zero,add_zero,Submodule.coe_smul,smul_mulVec]
  · intro k h
    rw [he,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      R.lv,R.lw,smul_zero,smul_zero,add_zero,add_zero,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right R.hz
  · intro h g a
    rw [he,h,g,Pi.zero_apply,zero_smul,zero_smul,zero_add,add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

omit [CompleteSpace K] in
lemma count_system (R : Relation d v) (k c : Fin 3) (hc : v c ≠ 0)
    (test : ∀ T : ↥(system d v).ker,
      (∀ e, R.l ⬝ᵥ T.val k e = 0) → (∀ a e, T.val a e ∈ K ∙ v))
    (skew : ∀ T : ↥(system d v).ker, (∀ a e, T.val a e ∈ K ∙ v) →
      ∀ a b, block d v c T a b + block d v c T b a = 0) :
    Function.Surjective (system d v) := by
  let f : ↥(system d v).ker →ₗ[K] Vec 3 K × Vec 3 K := {
    toFun T := (![T.val 0 1 c,T.val 0 2 c,T.val 1 2 c],fun e => R.l ⬝ᵥ T.val k e)
    map_add' T L := by
      apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · funext e; exact dotProduct_add R.l (T.val k e) (L.val k e)
    map_smul' t T := by
      apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · funext e; exact dotProduct_smul t R.l (T.val k e) }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro T ht
    have h := test T fun e => congrFun (congrArg Prod.snd ht) e
    have he := congrArg Prod.fst ht
    exact block_zero d v hc h (diag _ (skew T h) (congrFun he 0) (congrFun he 1) (congrFun he 2))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have eq := (system d v).finrank_range_add_finrank_ker
  rw [show Module.finrank K (Triple K) = 27 by
    rw [Module.finrank_pi_fintype]; simp [Mat,Module.finrank_matrix]] at eq
  rw [show Module.finrank K (Vec 3 K × Vec 3 K) = 6 by simp [Vec,Module.finrank_prod]] at le
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have := Submodule.finrank_le (system d v).range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at this ⊢
  omega

theorem onto_system [IsAlgClosed K] (D : Direction d v) (hs : Stable d v) (Y : Exchange d v)
    (R : Relation d v) : Function.Surjective (system d v) := by
  obtain ⟨k,hk⟩ := nonzero_coord R.nx
  obtain ⟨c,hc⟩ := nonzero_coord D.nv
  apply count_system R k c hc
  · intro T ht a e
    obtain ⟨x,y,eq,hx,hy⟩ := split D R (fun j => T.val j e)
    have rel : Rel d v R.z R.w x y := fun B => (eq B).trans (equation d v T e B)
    obtain ⟨u,w⟩ := unique_rel D hs Y R rel hk (hx k (ht e))
    exact hy u w a
  · intro T h
    exact no_conic d v hs D.nz D.cov _ Y.nonzero _ fun i _ => block_eval d v c h i

end
end MatrixAlgebras.R017773.Flags
