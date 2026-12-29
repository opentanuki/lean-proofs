import MatrixAlgebras.R017773.RowRelations

/-! Restrict a full row to the zero set of another row. At eight
missing labels external splitting gives a relation. If the active
columns span the full space, small product rank gives the same
conclusion at the chosen sample. -/
namespace MatrixAlgebras.R017773.RowRank
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
open MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.RectCut
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)

def blockSet (d : SquareAlgorithm K 21) (s t : Vec 3 K) : Support 21 := by
  classical
  exact (on d s).filter fun i => beta d (vecMulVec t s) i = 0

lemma block_iff (t : Vec 3 K) (i : Fin 21) :
    i ∈ blockSet d s t ↔ i ∈ on d s ∧ beta d (vecMulVec t s) i = 0 := by
  classical
  simp [blockSet]

lemma active (i : Fin 21) (hi : i ∈ on d s) : i ∈ P.J := by
  rw [P.retained_eq]
  exact ((on_iff _).mp hi).1

lemma visible {x : Vec 3 K} {i : P.J} (h : P.rows x i ≠ 0) :
    i.val ∈ on d s := by
  apply (on_iff _).mpr
  refine ⟨P.retained_eq ▸ i.property,?_⟩
  intro h'
  exact h (by rw [P.row_apply,Frame.eval_row,h',zero_dotProduct])

def mask (d : SquareAlgorithm K 21) (s x t : Vec 3 K) (i : Fin 21) :=
  if i ∈ blockSet d s t then beta d (vecMulVec x s) i else 0

lemma mask_eq (x t : Vec 3 K) (i : P.J) [Decidable (P.rows t i = 0)] :
    mask d s x t i.val = if P.rows t i = 0 then P.rows x i else 0 := by
  unfold mask
  split
  · rename_i h
    rw [ite_eq_left (show P.rows t i = 0 by rw [P.row_apply]; exact ((block_iff _ _).mp h).2),
      P.row_apply]
  rename_i h
  split
  · rename_i he
    exact (not_ne_iff.mp fun n => h ((block_iff _ _).mpr
      ⟨visible P n,(P.row_apply _ _).symm.trans he⟩)).symm
  rfl

lemma support (x t : Vec 3 K) : ∀ i ∉ retained d s, mask d s x t i = 0 := by
  intro i hi
  exact ite_eq_right fun h => hi ((on_iff _).mp ((block_iff _ _).mp h).1).1

include P in
lemma eight (n : (off d s).card = 8) (x t : Vec 3 K) :
    mask d s x t ∈ Rel d s := by
  classical
  have sub : off d s ⊆ Frame.labels (cycle d) s := by
    intro i hi
    apply Frame.mem_labels.mpr
    intro z
    rw [cycle_U,dotProduct_mulVec,((off_iff _).mp hi).2,zero_dotProduct]
  have bound := card_le_card sub
  have budget : Budget (cycle d) s := by
    obtain ⟨I,hI,he⟩ := Sections.two le_rfl (cycle d) s P.ns
    refine ⟨I,?_,he⟩
    rw [outside,card_compl,Fintype.card_fin]
    omega
  refine ⟨support _ _,?_⟩
  intro u z hz C
  obtain ⟨D,hD⟩ := External.split P.ns budget C t
  let f (i : Fin 21) := (u ⬝ᵥ point d z i) * mask d s x t i * gamma d i C
  change (∑ i, f i) = _
  rw [← sum_subset (subset_univ P.J) (fun i _ hi => by
    rw [P.retained_eq] at hi; simp [f,support x t i hi]),← sum_coe_sort P.J f]
  apply Eq.trans _ (RayDimension.cancel P x u z hz (C - D))
  apply sum_congr rfl
  intro i _
  by_cases hn : P.rows x i = 0
  · simp [f,mask_eq P,hn]
  have ho : i.val ∈ outside (cycle d) s :=
    (mem_outside _).mpr ⟨x,by rw [b,cycle_U,dotProduct_mulVec]; exact hn⟩
  have h : gammaForm d i.val D = if P.rows t i = 0 then 0 else gammaForm d i.val C := by
    have h := hD i.val ho
    rw [b,cycle_U,dotProduct_mulVec] at h
    exact h
  change _ * mask d s x t i.val * gammaForm d i.val C = _
  rw [mask_eq P,map_sub,h]
  split <;> simp

variable {x : Vec 3 K}
def Spans : Prop := ∀ l : Vec 3 K, (∀ i ∈ on d s, l ⬝ᵥ point d P.v i = 0) → l = 0

lemma injective (gen : General d s x) (all : Spans P) :
    Function.Injective (P.code x) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro l hl
  apply all
  intro i hi
  have he : (l ⬝ᵥ point d P.v i) * beta d (vecMulVec x s) i = 0 :=
    congrFun hl ⟨i,active P i hi⟩
  exact (mul_eq_zero.mp he).resolve_right (gen i hi)

lemma fills (gen : General d s x) (all : Spans P) (small : Module.finrank K P.G ≤ 3)
    (u t : Vec 3 K) :
    ∃ v, ∀ i : P.J, (v ⬝ᵥ point d P.v i.val) * P.rows x i =
      (u ⬝ᵥ point d P.v i.val) * P.rows t i := by
  have eq : (P.code x).range = P.G := by
    apply Submodule.eq_of_le_of_finrank_le (P.code_le x)
    rw [LinearMap.finrank_range_of_inj (injective P gen all),
      show Module.finrank K (Vec 3 K) = 3 by simp [Vec]]
    exact small
  have mem := P.code_le t (show P.code t u ∈ (P.code t).range from ⟨_,rfl⟩)
  rw [← eq] at mem
  obtain ⟨v,hv⟩ := mem
  exact ⟨v,fun i => by rw [P.row_apply,P.row_apply]; exact congrFun hv i⟩

lemma isolated (gen : General d s x) (all : Spans P) (small : Module.finrank K P.G ≤ 3)
    (u t : Vec 3 K) (S : Finset ↥P.J) :
    ∃ v, (∀ i : P.J, P.rows t i = 0 → v ⬝ᵥ point d P.v i.val = u ⬝ᵥ point d P.v i.val ∨
         P.rows x i = 0) ∧
      ∀ i ∈ S, P.rows t i ≠ 0 → v ⬝ᵥ point d P.v i.val = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨u,fun _ _ => Or.inl rfl,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨v,hv,hS⟩ := ih
    by_cases h : P.rows t i = 0
    · exact ⟨v,hv,fun j hj hj' => hS j ((mem_insert.mp hj).resolve_left
        (fun e => hj' (e ▸ h))) hj'⟩
    have nx : ∀ j : P.J, P.rows t j ≠ 0 → P.rows x j ≠ 0 :=
      fun j hj => by rw [P.row_apply]; exact gen j (visible P hj)
    obtain ⟨w,hw⟩ := fills P gen all small v t
    let c := P.rows x i / P.rows t i
    refine ⟨v - c • w,?_,?_⟩
    · intro j hj
      by_cases n : P.rows x j = 0
      · exact Or.inr n
      have eq : w ⬝ᵥ point d P.v j.val = 0 :=
        (mul_eq_zero.mp ((hw j).trans (by rw [hj,mul_zero]))).resolve_right n
      exact Or.inl (by rw [sub_dotProduct,smul_dotProduct,eq,smul_zero,sub_zero]
                       exact (hv j hj).resolve_right n)
    intro j hj hn
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    rcases mem_insert.mp hj with eq|hj
    · subst j
      have he := hw i
      unfold c
      apply mul_right_cancel₀ h
      rw [zero_mul,sub_mul,← he,mul_right_comm _ _ (P.rows t i),div_mul_cancel₀ _ h,
        mul_comm,sub_self]
    have eq : w ⬝ᵥ point d P.v j.val = 0 :=
      (mul_eq_zero.mp ((hw j).trans (by rw [hS j hj hn,zero_mul]))).resolve_right (nx j hn)
    rw [eq,mul_zero,hS j hj hn,sub_zero]

lemma vanish (gen : General d s x) (all : Spans P) (small : Module.finrank K P.G ≤ 3)
    (t u : Vec 3 K) (C : Mat K) :
    (∑ i, (u ⬝ᵥ point d P.v i) * mask d s x t i * gamma d i C) = 0 := by
  classical
  obtain ⟨v,hv,hz⟩ := isolated P gen all small u t univ
  let f := fun i => (u ⬝ᵥ point d P.v i) * mask d s x t i * gamma d i C
  rw [← sum_subset (subset_univ P.J) (fun i _ hi => by
    rw [P.retained_eq] at hi; simp [support x t i hi]),← sum_coe_sort P.J f]
  apply Eq.trans _ (RayDimension.cancel P x v _ P.sv C)
  apply sum_congr rfl
  intro i _
  unfold f
  rw [mask_eq P]
  split
  · rename_i h
    rcases hv i h with h'|h'
    · rw [h']; rfl
    rw [h',mul_zero,mul_zero,zero_mul,zero_mul]
  rename_i h
  simp [hz _ (mem_univ _) h]

end
end MatrixAlgebras.R017773.RowRank
