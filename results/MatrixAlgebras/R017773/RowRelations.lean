import MatrixAlgebras.R017773.AtomFinish
import MatrixAlgebras.R017773.PartialCut

/-! The relations among the projected first and third factors have
dimension at most three. Eliminate a basis of relations and use the
fourteen-label bound after deleting one additional test coordinate. -/
namespace MatrixAlgebras.R017773.RowRank
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
open MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.RectCut
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)

def Rel (d : SquareAlgorithm K 21) (s : Vec 3 K) : Submodule K (Fin 21 → K) where
  carrier := {w | (∀ i ∉ retained d s, w i = 0) ∧
    ∀ (u z : Vec 3 K), s ⬝ᵥ z = 0 → ∀ C : Mat K,
      (∑ i, (u ⬝ᵥ point d z i) * w i * gamma d i C) = 0}
  zero_mem' := by simp
  add_mem' hx hy := by
    refine ⟨fun i hi => by rw [Pi.add_apply,hx.1 i hi,hy.1 i hi,add_zero],?_⟩
    intro u z hz C
    simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib,hx.2 u z hz C,hy.2 u z hz C,add_zero]
  smul_mem' c x hx := by
    refine ⟨fun i hi => by rw [Pi.smul_apply,hx.1 i hi,smul_zero],?_⟩
    intro u z hz C
    rw [← mul_zero c,← hx.2 u z hz C,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply,smul_eq_mul]; ring

variable {I : Support 21}

structure Reduced (d : SquareAlgorithm K 21) (s : Vec 3 K) (I : Support 21) where
  word : Mat K →ₗ[K] (Fin 21 → K)
  zero : ∀ B, ∀ i ∈ I, word B i = 0
  valid : ∀ B, (fun i => beta d B i - word B i) ∈ Rel d s

lemma reduce (d : SquareAlgorithm K 21) (s : Vec 3 K) :
    ∃ I ⊆ retained d s, I.card = Module.finrank K (Rel d s) ∧ Nonempty (Reduced d s I) := by
  let f (i : Fin 21) := (LinearMap.proj i).comp (Rel d s).subtype
  have inj (x : Rel d s) (h : ∀ i ∈ retained d s, f i x = 0) : x = 0 := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ retained d s
    · exact h i hi
    exact x.property.1 i hi
  obtain ⟨I,hi,sz,e,he⟩ := exists_eval_basis_in _ _ inj
  let correction := e.symm.toLinearMap.comp (LinearMap.pi (fun i : I => betaForm d i.val))
  let y := LinearMap.pi (betaForm d)
  refine ⟨I,hi,sz,⟨⟨y - (Rel d s).subtype.comp correction,?_,?_⟩⟩⟩
  · intro B i hi
    change beta d B i - f i (correction B) = 0
    rw [← he _ (⟨i,hi⟩ : I)]
    exact sub_eq_zero.mpr (congrFun (e.apply_symm_apply (fun i : I => beta d B i.val)) ⟨i,hi⟩).symm
  intro B
  have eq : (fun i => beta d B i - (y - (Rel d s).subtype.comp correction) B i) =
      (correction B).val := by
    funext i
    change beta d B i - (beta d B i - (correction B).val i) = _
    rw [sub_sub_cancel]
  rw [eq]
  exact (correction B).property

variable (S : Axes s) (M : Reduced d s I)
def Reduced.block (i : Fin 21) : Lift K :=
  of fun a e => M.word (RectCut.left S a (Pi.single e 1)) i

lemma Reduced.block_eq (i : Fin 21) (a : Fin 2) (z : Vec 3 K) :
    (M.block S i *ᵥ z) a = M.word (RectCut.left S a z) i := by
  have eq : z = ∑ e, z e • Pi.single e (1 : K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change (∑ e, M.word (RectCut.left S a (Pi.single e 1)) i * z e) = _
  conv_rhs => rw [eq,map_sum,map_sum]
  rw [Finset.sum_apply]
  exact sum_congr rfl fun _ _ => by rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma Reduced.full (a : Fin 2) (z : Vec 3 K) (B : Mat K) (C : Lift K) :
    (∑ i, (M.block S i *ᵥ z) a * gammaForm d i B * form S d i C) =
      (C *ᵥ (B *ᵥ z)) a := by
  let idB : EraseB d s ∅ := ⟨LinearMap.id,fun _ _ _ => rfl,fun _ i hi => (notMem_empty i hi).elim⟩
  rw [← full_eval S idB,← sub_eq_zero,← sum_sub_distrib]
  have ef (i) : form S d i C = ∑ b : Fin 2, C b ⬝ᵥ (U d i *ᵥ (S.into *ᵥ Pi.single b 1)) := rfl
  simp_rw [M.block_eq,RectCut.block_eq,ef,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  let v := S.into *ᵥ Pi.single b 1
  have h := (M.valid (RectCut.left S a z)).2 (C b) v (column S _) B
  rw [← neg_zero,← h,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change M.word (RectCut.left S a z) i * gamma d i B * (C b ⬝ᵥ point d v i) -
      beta d (RectCut.left S a z) i * gamma d i B * (C b ⬝ᵥ point d v i) = _
  ring

include M in
lemma Reduced.size (G : Support 21) (L : Lift K →ₗ[K] K)
    (h : ∀ i ∉ G, i ∈ I ∨ ∀ C ∈ L.ker, form S d i C = 0) : 14 ≤ G.card := by
  let R : Rect.Model K (↥G) (↥L.ker) 3 := {
    U i := M.block S i.val
    β i := gammaForm d i.val
    γ i := (form S d i.val).comp L.ker.subtype
    test := L.ker.subtype
    inj := L.ker.subtype_injective
    full := full_five L
    eval := by
      intro a z B C
      let f i := (M.block S i *ᵥ z) a * gammaForm d i B * form S d i C.val
      change (∑ i : G, f i.val) = _
      rw [sum_coe_sort G f,sum_subset (subset_univ G) (fun i _ hi => ?_)]
      · exact M.full S a z B C.val
      unfold f
      rcases h i hi with ht|ht
      · rw [M.block_eq,M.zero _ i ht,zero_mul,zero_mul]
      · rw [ht _ C.property,mul_zero] }
  rw [← Fintype.card_coe]
  exact R.fourteen (five L)

omit M in
lemma outside_form (i : Fin 21) (hi : i ∉ retained d s) (C : Lift K) : form S d i C = 0 := by
  change (∑ j : Fin 2, C j ⬝ᵥ (U d i *ᵥ (S.into *ᵥ Pi.single j 1))) = 0
  apply sum_eq_zero
  intro j _
  have e : U d i *ᵥ (S.into *ᵥ Pi.single j 1) = 0 := by
    by_contra h
    exact hi ((retained_iff i).mpr ⟨_,column S _,h⟩)
  rw [e,dotProduct_zero]

omit M in
theorem bound (h : (retained d s).card = 18) : Module.finrank K (Rel d s) ≤ 3 := by
  obtain ⟨I,hi,sz,⟨N⟩⟩ := reduce d s
  obtain ⟨S⟩ := axes (s:=s)
  let G := retained d s \ I
  have hG : G.card = 18 - I.card := by rw [show G = _ from rfl,card_sdiff_of_subset hi,h]
  have always (i) (e : i ∉ G) : i ∈ I ∨ i ∉ retained d s :=
    or_iff_not_imp_left.mpr fun n m => e (mem_sdiff.mpr ⟨m,n⟩)
  have first := N.size S G 0 (by
    intro i e
    exact (always i e).imp_right fun t C _ => outside_form S i t C)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.card by omega)
  have second := N.size S (G.erase i) (form S d i) (by
    intro j e
    by_cases hj : j = i
    · subst j; exact Or.inr fun _ h => h
    have eq := always j fun h' => e (mem_erase.mpr ⟨hj,h'⟩)
    exact eq.imp_right fun t C _ => outside_form S j t C)
  rw [card_erase_of_mem hi] at second
  omega

end
end MatrixAlgebras.R017773.RowRank
