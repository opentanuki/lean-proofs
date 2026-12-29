import MatrixAlgebras.R017773.FiveDirections

/-!
A part of five atoms is impossible once each of them meets at least
two atoms of each adjacent part. Count common neighbors in that part
both by pairs of adjacent-part atoms and by the five target atoms.
-/
namespace MatrixAlgebras.R017773.FiveDirections
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.AtomGraph MatrixAlgebras.R017773.Few
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {a b : Fin 3}
variable {X Y : Support 21}

def Degree (d : SquareAlgorithm K 21) : Prop :=
  ∀ a b, a ≠ b → ∀ X ∈ parts d a, 2 ≤ (neighbors X (parts d b)).card

lemma contained (h : (parts d 2).card = 5) (ha : a ≠ 2) :
    labels d a ⊆ labels d 2 := by
  intro i hi
  obtain ⟨X,hx,hix⟩ := mem_biUnion.mp hi
  have ht : (neighbors X (parts d 2)).card = 3 := by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact other h hx
    exact three h hx
  rw [upper ha hx] at ht
  have eq : X ∩ labels d 2 = X :=
    eq_of_subset_of_card_le inter_subset_left (by rw [parts_triple d _ _ hx,ht])
  exact inter_subset_right (show i ∈ X ∩ labels d 2 by rw [eq]; exact hix)

lemma count (hab : a ≠ b) :
    ∑ X ∈ parts d a, (neighbors X (parts d b)).card = (labels d a ∩ labels d b).card := by
  rw [label_overlap]
  exact sum_congr rfl fun _ hx => upper hab hx

lemma exact_count (h : (parts d 2).card = 5) (ha : a ≠ 2) :
    ∑ X ∈ parts d 2, (neighbors X (parts d a)).card = (parts d a).card * 3 := by
  rw [count ha.symm,inter_eq_right.mpr (contained h ha),label_count]

lemma bounds (h : (parts d 2).card = 5) (hd : Degree d) (ha : a ≠ 2) :
    4 ≤ (parts d a).card ∧ (parts d a).card ≤ 5 := by
  have hs := card_le_card (contained h ha)
  rw [label_count,label_count,h] at hs
  have hb : (∑ _ ∈ parts d 2, 2) ≤ ∑ X ∈ parts d 2, (neighbors X (parts d a)).card :=
    sum_le_sum (hd _ _ ha.symm)
  rw [sum_const,smul_eq_mul,h,exact_count h ha] at hb
  omega

abbrev commonCount (d : SquareAlgorithm K 21) (X Y : Support 21) :=
  (neighbors X (parts d 2) ∩ neighbors Y (parts d 2)).card

def total (d : SquareAlgorithm K 21) :=
  ∑ X ∈ parts d 0, ∑ Y ∈ parts d 1, commonCount d X Y

lemma triple_count (d : SquareAlgorithm K 21) :
    total d = ∑ F ∈ parts d 2,
      (neighbors F (parts d 0)).card * (neighbors F (parts d 1)).card := by
  classical
  have expand (X Y : Support 21) : commonCount d X Y =
      ∑ F ∈ parts d 2, (if (F ∩ X).Nonempty then 1 else 0) *
        (if (F ∩ Y).Nonempty then 1 else 0) := by
    have eq : neighbors X (parts d 2) ∩ neighbors Y (parts d 2) =
        (parts d 2).filter fun F => (F ∩ X).Nonempty ∧ (F ∩ Y).Nonempty := by
      ext F
      simp only [mem_inter,mem_neighbors,mem_filter,inter_comm X F,inter_comm Y F]
      tauto
    rw [commonCount,eq,card_filter]
    exact sum_congr rfl fun F _ => by
      by_cases hx : (F ∩ X).Nonempty <;> by_cases hy : (F ∩ Y).Nonempty <;> simp [hx,hy]
  unfold total
  simp_rw [expand]
  calc
    _ = ∑ X ∈ parts d 0, ∑ F ∈ parts d 2, ∑ Y ∈ parts d 1,
        (if (F ∩ X).Nonempty then 1 else 0) * (if (F ∩ Y).Nonempty then 1 else 0) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro F _
      rw [neighbors,neighbors,card_filter,card_filter,sum_mul]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm


lemma lower_count (h : (parts d 2).card = 5) (hd : Degree d) :
    6 * (parts d 0).card + 6 * (parts d 1).card ≤ total d + 20 := by
  have hs :
      (∑ F ∈ parts d 2, (2 * (neighbors F (parts d 0)).card + 2 * (neighbors F (parts d 1)).card))
      ≤ ∑ F ∈ parts d 2,
        ((neighbors F (parts d 0)).card * (neighbors F (parts d 1)).card + 4) := by
    apply sum_le_sum
    intro F hf
    have ha := hd 2 0 (by decide) F hf
    have hb := hd 2 1 (by decide) F hf
    have hc := atMostThree (a := 2) (b := 0) (by decide) hf
    have he := atMostThree (a := 2) (b := 1) (by decide) hf
    obtain hf' | hf' : (neighbors F (parts d 0)).card = 2 ∨
      (neighbors F (parts d 0)).card = 3 := by omega
    all_goals rw [hf']; omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← triple_count,sum_const,
    smul_eq_mul,h,exact_count h (a := 0) (by decide),exact_count h (a := 1) (by decide)] at hs
  omega

lemma lower_three (h : (parts d 2).card = 5) (hd : Degree d) :
    9 * (parts d 0).card + 9 * (parts d 1).card ≤ total d + 45 := by
  have hs :
      (∑ F ∈ parts d 2, (3 * (neighbors F (parts d 0)).card + 3 * (neighbors F (parts d 1)).card))
      ≤ ∑ F ∈ parts d 2,
        ((neighbors F (parts d 0)).card * (neighbors F (parts d 1)).card + 9) := by
    apply sum_le_sum
    intro F hf
    have ha := hd 2 0 (by decide) F hf
    have hb := hd 2 1 (by decide) F hf
    have hc := atMostThree (a := 2) (b := 0) (by decide) hf
    have he := atMostThree (a := 2) (b := 1) (by decide) hf
    obtain hf' | hf' : (neighbors F (parts d 0)).card = 2 ∨
      (neighbors F (parts d 0)).card = 3 := by omega
    all_goals rw [hf']; omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← triple_count,sum_const,
    smul_eq_mul,h,exact_count h (a := 0) (by decide),exact_count h (a := 1) (by decide)] at hs
  omega

lemma pointwise (h : (parts d 2).card = 5) (hx : X ∈ parts d 0) (hy : Y ∈ parts d 1) :
    commonCount d X Y + (if (X ∩ Y).Nonempty then 1 else 0) ≤
      2 + (if neighbors X (parts d 2) = neighbors Y (parts d 2) then 1 else 0) := by
  split
  · rename_i hh
    have le : commonCount d X Y ≤ 1 :=
      CommonColumn.common (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
        hx hy hh
    omega
  have ha := other h hx
  have hb := three h hy
  have le := card_le_card (inter_subset_left
    (s₁ := neighbors X (parts d 2)) (s₂ := neighbors Y (parts d 2)))
  unfold commonCount
  split
  · omega
  · rename_i hn
    by_contra! hc
    exact hn ((eq_of_subset_of_card_le inter_subset_left (by omega :
      (neighbors X (parts d 2)).card ≤ (neighbors X (parts d 2) ∩
        neighbors Y (parts d 2)).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))

lemma upper_count [Infinite K] (h : (parts d 2).card = 5) :
    total d + (labels d 0 ∩ labels d 1).card ≤
      (parts d 0).card * (2 * (parts d 1).card + 1) := by
  have le (X) (hx : X ∈ parts d 0) :
      (∑ Y ∈ parts d 1, commonCount d X Y) + (neighbors X (parts d 1)).card ≤
      2 * (parts d 1).card + 1 := by
    rw [neighbors,card_filter,← sum_add_distrib]
    refine (sum_le_sum fun Y hy => pointwise h hx hy).trans ?_
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,← card_filter]
    apply Nat.add_le_add_left
    apply card_le_one.mpr
    intro Y hy Z hz
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    obtain ⟨hz',ez⟩ := mem_filter.mp hz
    exact unique h hy' hz' (ey.symm.trans ez)
  have hs := sum_le_sum le
  rw [sum_add_distrib,count (a := 0) (b := 1) (by decide),sum_const,smul_eq_mul] at hs
  exact hs


theorem no_five [Infinite K] (h : (parts d 2).card = 5) (hd : Degree d) : False := by
  have he := card_union_add_card_inter (labels d 0) (labels d 1)
  have le := card_le_card (union_subset (contained (a := 0) h (by decide))
    (contained (a := 1) h (by decide)))
  rw [label_count,label_count] at he
  rw [label_count,h] at le
  obtain ⟨ha,ha'⟩ := bounds h hd (a := 0) (by decide)
  obtain ⟨hb,hb'⟩ := bounds h hd (a := 1) (by decide)
  have ht := lower_count h hd
  have ht' := lower_three h hd
  have hu := upper_count h
  obtain he' | he' : (parts d 0).card = 4 ∨ (parts d 0).card = 5 := by omega
  all_goals rw [he'] at hu; omega

end
end MatrixAlgebras.R017773.FiveDirections

