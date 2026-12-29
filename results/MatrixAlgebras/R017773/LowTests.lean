import MatrixAlgebras.R017773.LineCapacity

/-! Every full target restricts to a stationary group. Four independent
high outputs leave space for only the five given low tests. This
dispenses with a separate bound on projected lines. -/
namespace MatrixAlgebras.R017773.LowTests
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Sampling MatrixAlgebras.R017773.Response MatrixAlgebras.R017773.FixedProducts
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {B : Mat K} {X : Support 21}
variable {E : AtomData d B X}
variable (P : Tests E) (Q : Pair E)

lemma in_range (h : Regular Q) (hx : X ∈ parts d 1) {C : Mat K}
    (hc : ∀ i ∈ high Q, gamma d i C = 0) : C ∈ (combine P).range := by
  have hex (i : Fin 21) : ∃ c : K, i ∉ X → i ∉ high Q →
      U d i *ᵥ Q.z 1 = c • (U d i *ᵥ Q.z 0) := by
    by_cases hi : i ∈ X
    · exact ⟨0,fun h' => False.elim (h' hi)⟩
    by_cases hh : i ∈ high Q
    · exact ⟨0,fun _ h' => False.elim (h' hh)⟩
    obtain ⟨c,hc'⟩ := scalar Q h i hi hh
    exact ⟨c,fun _ _ => hc'⟩
  choose t ht using hex
  let f : ↥Xᶜ → K := fun i => mixed (d := d) t (0,C) i.val
  have hf : f ∈ (project Q).ker := by
    change project Q f = 0
    rw [project,Fintype.linearCombination_apply]
    exact (sum_coe_sort Xᶜ (fun i => mixed (d := d) t (0,C) i • product Q i)).trans
      (relation Q t ht _ hc)
  rw [← fill Q (combine P) t ht (high_zero P Q) h (injective P) hx
    (by rw [Fintype.card_coe,P.five])] at hf
  obtain ⟨w,hw⟩ := hf
  refine ⟨w.2,?_⟩
  ext a e
  apply sub_eq_zero.mp
  have hb := high_zero P Q w.2
  have hz (c) :
      Q.z 0 c * (w.1 a e - (0 : Mat K) a e) + Q.z 1 c * (combine P w.2 a e - C a e) = 0 := by
    rw [mul_sub,mul_sub,sub_add_sub_comm,← recover Q t ht (w.1,combine P w.2) hb,
      ← recover Q t ht (0,C) hc]
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro i hi
    rw [show mixed (d := d) t (w.1,combine P w.2) i = mixed (d := d) t (0,C) i from
      congrFun hw ⟨i,hi⟩]
  exact (independent_z Q h _ _ hz).2


lemma carrier (h : Regular Q) (hx : X ∈ parts d 1) (g : P.groups) :
    Placement.Slice (d := d) X g.val (P.data g).a (P.data g).s := by
  have li := product_independent Q h hx P
  let H := P.data g
  refine ⟨disjoint_left.mpr (fun i hi => mem_compl.mp (H.sub hi)),H.active,H.support,?_⟩
  exact independent_V Q h li H.sub (fun i hi => H.fixed i hi _ Q.left.inPlane)

lemma size (h : Regular Q) (hx : X ∈ parts d 1) (g : P.groups) :
    2 ≤ g.val.card := by
  have := StationaryRows.budget E (carrier P Q h hx g) (P.data g).live
  omega

lemma subordinate (c : P.groups → K) (g : P.groups) (hc : c g ≠ 0)
    {F : Support 21} (hs : IsSupport (cycle d) (combine P c) F) : g.val ⊆ F \ X := by
  intro i hi
  refine mem_sdiff.mpr ⟨(hs i).mpr ?_,mem_compl.mp ((P.data g).sub hi)⟩
  have he : beta (cycle d) (combine P c) i = gamma d i (combine P c) := by simp [beta,gamma]
  rw [he,evaluate,sum_eq_single g]
  · exact mul_ne_zero hc ((P.data g).active _ hi)
  · intro j _ hne
    have hz : gamma d i (matrix P j) = 0 := by
      by_contra hn
      have hj := ((P.data j).support i hn).resolve_right (mem_compl.mp ((P.data g).sub hi))
      exact disjoint_left.mp (P.disjoint j.property g.property
        (fun hh => hne (Subtype.ext hh))) hj hi
    rw [hz,mul_zero]
  · simp

lemma shorten (h : Regular Q) (hx : X ∈ parts d 1) (F : Support 21)
    (hf : F ∈ parts d 2) : F \ X ∈ P.groups := by
  obtain ⟨C,hC,⟨L⟩⟩ := Frame.c_data hf
  have hz (i : Fin 21) (hi : i ∈ high Q) : gamma d i C = 0 := by
    by_contra hn
    have hif : i ∈ F := (hC i).mpr (by simpa [beta,gamma] using hn)
    exact Shortening.low (fun z _ => Shortening.full_line L hC i hif z) hi
  obtain ⟨c,he⟩ := in_range P Q h hx hz
  subst C
  have hf3 := parts_triple d 2 F hf
  have cn : ∃ g, c g ≠ 0 := by
    by_contra! h0
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
    apply (hC i).mp hi
    rw [show c = 0 by exact funext h0,map_zero]
    simp [beta]
  obtain ⟨g,hg⟩ := cn
  have hg' := subordinate P c g hg hC
  have vanish (j : P.groups) (hn : j ≠ g) : c j = 0 := by
    by_contra hn'
    have hj' := subordinate P c j hn' hC
    have hh := card_le_card ((union_subset hj' hg').trans sdiff_subset)
    rw [card_union_of_disjoint (show Disjoint j.val g.val from P.disjoint j.property g.property (fun hh => hn (Subtype.ext hh)))] at hh
    have h₁ := size P Q h hx j
    have h₂ := size P Q h hx g
    omega
  have back : F \ X ⊆ g.val := by
    intro i hi
    obtain ⟨hif,hix⟩ := mem_sdiff.mp hi
    have hn : gamma d i (combine P c) ≠ 0 := by simpa [beta,gamma] using (hC i).mp hif
    rw [evaluate,sum_eq_single g] at hn
    · exact ((P.data g).support i (right_ne_zero_of_mul hn)).resolve_right hix
    · intro j _ hj
      rw [vanish j hj,zero_mul]
    · simp
  rw [Subset.antisymm back hg']
  exact g.property


def family [Infinite K] (h : Regular Q) (hx : X ∈ parts d 1) :
    StationaryRows.Family d X where
  groups := P.groups
  disjoint := P.disjoint
  five := P.five
  total := P.total
  live g hg := (P.data ⟨g,hg⟩).live
  carrier g hg := ⟨_,_,carrier P Q h hx ⟨g,hg⟩⟩
  shorten := shorten P Q h hx
  extend := by
    intro g hg hsize
    exact Shortening.extend E (Line.capacity d le_rfl) (carrier P Q h hx ⟨g,hg⟩) hsize

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    Nonempty (Tests A) ∧ ∃ R : Pair A, Regular R

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

theorem families [Infinite K] (h : Oriented d) : StationaryRows.Families d := by
  intro X hx
  obtain ⟨B,hs,⟨A⟩⟩ := Frame.b_data hx
  obtain ⟨⟨P⟩,Q,hq⟩ := h hx hs A
  exact ⟨family P Q hq hx⟩

theorem samples (h : Oriented d) : Requirements.LocalSamples d :=
  fun _ _ hx S => (h (mem_filter.mp hx).1 S.supp S.E).2

theorem requirements [Infinite K] (h : Data d) : Requirements.Data d where
  families a := ⟨families (h a).1,families (h a).2⟩
  samples a := ⟨samples (h a).1,samples (h a).2⟩

end
end MatrixAlgebras.R017773.LowTests

