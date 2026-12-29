import MatrixAlgebras.R017773.Extras
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The four-vertex constraint from a reconstruction on a plane.
The linear reconstruction and the projected group data are hypotheses.
The trace computation, forcing a singleton into a projected group, and
the bound on the number of vertices are proved below. -/

namespace MatrixAlgebras.R017773.Few

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Placement
open MatrixAlgebras.R017773.AtomGraph

variable {K : Type*} [Field K] {r : ℕ}

noncomputable section

abbrev Restriction (K : Type*) := Matrix (Fin 3) (Fin 2) K
abbrev Lift (K : Type*) := Matrix (Fin 2) (Fin 3) K

/-- A rank-two projected label contributes an alternating two-dimensional factor. -/
def AlternatingLift (D : Restriction K) (T : Lift K) : Prop :=
  ∃ c : K, (∀ i, T 0 i = c * D i 1) ∧ (∀ i, T 1 i = -(c * D i 0))

/-- A stationary label contributes the same column direction in two slots. -/
def OnConic (D : Restriction K) (T : Lift K) (F : Mat K) : Prop :=
  ∃ (a : Vec 3 K) (b u : Vec 2 K),
    D = vecMulVec a b ∧ T = vecMulVec u a ∧ a ⬝ᵥ (F *ᵥ a) = 0

theorem trace_alternating {D : Restriction K} {T : Lift K} {F : Mat K}
    (h : AlternatingLift D T) (hf : Fᵀ = F) : (T * F * D).trace = 0 := by
  obtain ⟨c,h₀,h₁⟩ := h
  have he : (Dᵀ * F * D)ᵀ = Dᵀ * F * D := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hf, Matrix.mul_assoc]
  have hm := congrArg (fun M => M 0 1) he
  change (Dᵀ * F * D) 1 0 = (Dᵀ * F * D) 0 1 at hm
  have ha : (T * F * D) 0 0 = c * (Dᵀ * F * D) 1 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc Dᵀ, Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum]
    simp [h₀, mul_assoc]
  have hb : (T * F * D) 1 1 = -(c * (Dᵀ * F * D) 0 1) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc Dᵀ, Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum]
    simp [h₁, mul_assoc, Finset.sum_neg_distrib]
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, ha, hb, hm,
    add_neg_cancel]

theorem trace_conic {D : Restriction K} {T : Lift K} {F : Mat K}
    (h : OnConic D T F) : (T * F * D).trace = 0 := by
  obtain ⟨a,b,u,rfl,rfl,hf⟩ := h
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, hf,
    zero_smul, Matrix.trace_vecMulVec, dotProduct_zero]

section Trace
variable {d : SquareAlgorithm K r} {X G : Support r}

/-- Data for taking a partial trace. The set O₁ consists of the possible
rank-one restrictions outside the stationary groups. -/
structure Reconstruction (d : SquareAlgorithm K r) (X G : Support r) where
  D : Fin r → Restriction K
  T : Fin r → Lift K
  L : Mat K
  F : Mat K
  full : L.rank = 3
  symmetric : Fᵀ = F
  rank : 2 ≤ F.rank
  reconstruct : ∀ j : Fin 2,
    (∑ i ∈ Xᶜ, (T i * F * D i) j j • W d i) = L * F
  exceptional : Support r
  atMostOne : exceptional.card ≤ 1
  classify : ∀ i ∉ X, i ∉ exceptional → OnConic (D i) (T i) F ∨ AlternatingLift (D i) (T i)
  low : ∀ i ∉ X, i ∉ labels d 2 → i ∉ G → (U d i).rank ≤ 1 → i ∈ exceptional

variable (H : Reconstruction d X G)

/-- Taking the trace on the two-dimensional plane eliminates the alternating
terms and all five stationary directions. -/
theorem partial_trace :
    (∑ i ∈ Xᶜ, (H.T i * H.F * H.D i).trace • W d i) = (2 : K) • (H.L * H.F) := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, add_smul,
    Finset.sum_add_distrib, H.reconstruct, two_smul]

theorem one_term {i : Fin r} (hi : i ∉ X) (he : i ∈ H.exceptional) :
    (H.T i * H.F * H.D i).trace • W d i = (2 : K) • (H.L * H.F) := by
  rw [← partial_trace H, sum_eq_single_of_mem i (mem_compl.mpr hi)]
  intro j hj hji
  have hn : j ∉ H.exceptional := fun hj' => hji (card_le_one.mp H.atMostOne j hj' i he)
  rcases H.classify j (mem_compl.mp hj) hn with hon | halt
  · rw [trace_conic hon, zero_smul]
  · rw [trace_alternating halt H.symmetric, zero_smul]

include H in
theorem force_group [CharZero K] {i : Fin r} (hi : i ∉ X) (ho : i ∉ labels d 2)
    (hu : (U d i).rank ≤ 1) (hw : (W d i).rank ≤ 1) : i ∈ G := by
  by_contra h
  have ht := one_term H hi (H.low i hi ho h hu)
  have hr := Matrix.rank_mul_ge H.L H.F
  rw [H.full, Fintype.card_fin] at hr
  have h₂ : (2 : K) ≠ 0 := by norm_num
  have hc : (H.L * H.F).rank ≤ 1 := by
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h₂), ← ht]
    by_cases hz : (H.T i * H.F * H.D i).trace = 0
    · rw [hz, zero_smul, Matrix.rank_zero]; exact Nat.zero_le _
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hz)]
      exact hw
  have := H.rank
  omega

end Trace

section Singles
variable {d : SquareAlgorithm K r} {X Y : Support r} {B B' : Mat K}

/-- Remaining geometric inputs at a vertex with two neighbors in a four-vertex
part. The extra shortened test has a direction different from the single
basis column, and its restrictions are nonzero. -/
structure Local (E : AtomData d B X) where
  G : Support r
  a : Vec 3 K
  s : Vec 3 K
  slice : Slice (d := d) X G a s
  miss : ∀ k : X, k.val ∉ labels d 2 → E.z k ∉ K ∙ a
  nonzero : ∀ j ∈ G, ∃ z, E.y ⬝ᵥ z = 0 ∧ U d j *ᵥ z ≠ 0
  traceData : Reconstruction d X G

def two (d : SquareAlgorithm K r) : AtomGraph.Part (Fin r) :=
  (parts d 1).filter fun X => (neighbors X (parts d 2)).card = 2

/-- A label of each degree-two source atom outside the neighboring supports. -/
structure Single (d : SquareAlgorithm K r) (X : Support r) where
  test : Mat K
  E : AtomData d test X
  supp : IsSupport d test X
  label : X
  outside : label.val ∉ labels d 2

lemma single_of_two (hx : X ∈ two d) : Nonempty (Single d X) := by
  obtain ⟨hX,hdeg⟩ := mem_filter.mp hx
  have hsz := parts_triple d 1 X hX
  have hn : (X ∩ labels d 2).card = 2 := by
    refine Eq.trans ?_ hdeg
    rw [overlap_count, neighbors, card_filter]
    refine sum_congr rfl fun Y hY => ?_
    have ht := parts_thin d 1 2 (by decide) X hX Y hY
    split
    · rename_i he
      have hh := card_pos.mpr he
      omega
    · rename_i he
      simp [not_nonempty_iff_eq_empty.mp he]
  have hs := card_sdiff_add_card_inter X (labels d 2)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (X \ labels d 2).card by omega)
  obtain ⟨hiX,ho⟩ := mem_sdiff.mp hi
  obtain ⟨B,hb,⟨E⟩⟩ := parts_data d hX
  have h₁ : atPart d 1 = d := rfl
  rw [h₁] at hb E
  exact ⟨⟨B,E,hb,⟨i,hiX⟩,ho⟩⟩

/-- A singleton of any other degree-two source must lie in this source's
extra group, and its original first column has the projected direction. -/
theorem other_direction [CharZero K] (hx : X ∈ two d) (hy : Y ∈ two d) (hne : X ≠ Y)
    (E : AtomData d B X) (P : Local E) (R : Single d Y) :
    R.E.z R.label ∈ K ∙ P.a := by
  have hnot : R.label.val ∉ X := fun h =>
    hne (parts_separate d 1 X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1
      ⟨R.label.val,mem_inter.mpr ⟨h,R.label.property⟩⟩)
  have hu : (U d R.label.val).rank ≤ 1 := by
    rw [R.E.first]; exact rank_vecMulVec_le _ _
  have hw : (W d R.label.val).rank ≤ 1 := by
    have hn := mem_nonZeroDivisors_of_ne_zero ((R.supp _).mp R.label.property)
    rw [← rank_smul_of_mem_nonZeroDivisors _ hn, R.E.last]
    exact rank_vecMulVec_le _ _
  have hg := force_group P.traceData hnot R.outside hu hw
  obtain ⟨z,hz,hn⟩ := P.nonzero R.label.val hg
  have he : U d R.label.val *ᵥ z = (R.E.y ⬝ᵥ z) • R.E.z R.label := by
    rw [R.E.first, Matrix.vecMulVec_mulVec]
    ext
    simp [mul_comm]
  have hl := Extras.slice_line E P.slice R.label.val hg z hz
  have hm := Extras.reverse_line hn
    (Submodule.mem_span_singleton.mpr ⟨_, he.symm⟩ : U d R.label.val *ᵥ z ∈ K ∙ R.E.z R.label)
  exact Submodule.mem_span_singleton_trans hm hl

/-- The local reconstruction and geometric inputs in one orientation. -/
def Oriented (d : SquareAlgorithm K r) : Prop :=
  (parts d 2).card = 4 → ∀ X ∈ two d, ∀ S : Single d X, Nonempty (Local S.E)

/-- Three degree-two sources are impossible. Viewing the second and third
singles from the first puts them on a common column. Viewing the third
from the second would then give the excluded basis direction. -/
theorem few_forward [CharZero K] (h : Oriented d) (hc : (parts d 2).card = 4) :
    (two d).card ≤ 2 := by
  by_contra! hn
  obtain ⟨X,hx,Y,hy,Z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  obtain ⟨S⟩ := single_of_two hx
  obtain ⟨T⟩ := single_of_two hy
  obtain ⟨R⟩ := single_of_two hz
  obtain ⟨P⟩ := h hc X hx S
  obtain ⟨Q⟩ := h hc Y hy T
  have h₁ := other_direction hx hy hxy S.E P T
  have h₂ := other_direction hx hz hxz S.E P R
  have h₃ := other_direction hy hz hyz T.E Q R
  exact Q.miss T.label T.outside (Submodule.mem_span_singleton_trans h₁
    (Submodule.mem_span_singleton_trans (Extras.reverse_line (R.E.z_ne _) h₂) h₃))

end Singles

section Orientations
variable (d : SquareAlgorithm K r)

/-- Transpose each cyclic factor and reverse the first and third. -/
def flip : SquareAlgorithm K r where
  a := d.c
  b i := d.b i ∘ Tensor.rowMajorTranspose 3 3
  c := d.a
  coefficients x y z := by
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨c,e⟩,rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨f,g⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hh := d.coefficients (finProdFinEquiv (f,g)) (finProdFinEquiv (e,c))
      (finProdFinEquiv (a,b))
    rw [Tensor.matMul_apply] at hh ⊢
    simp [Tensor.rowMajorTranspose, eq_comm, and_comm] at hh ⊢
    rw [hh]
    exact sum_congr rfl fun i _ => by ring

private lemma eval_transpose {d' : SquareAlgorithm K r}
    (h : ∀ i, V d' i = (V d i)ᵀ) (B : Mat K) (i : Fin r) :
    beta d' B i = beta d Bᵀ i := by
  simp only [beta,h,transpose_apply]
  rw [sum_comm]

private lemma parts_transpose {d' : SquareAlgorithm K r} (a b : Fin 3)
    (h : ∀ i, V (atPart d' b) i = (V (atPart d a) i)ᵀ) : parts d' b = parts d a := by
  ext S
  rw [mem_parts, mem_parts]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨B,hs⟩
    exact ⟨Bᵀ, fun i => by rw [← eval_transpose _ h]; exact hs i⟩
  · rintro ⟨B,hs⟩
    exact ⟨Bᵀ, fun i => by rw [eval_transpose _ h, transpose_transpose]; exact hs i⟩

lemma flip_source : parts (flip d) 1 = parts d 1 := by
  apply parts_transpose
  intro i
  ext a b
  simp [atPart, V, flip, Tensor.rowMajorTranspose]

lemma flip_target : parts (flip d) 2 = parts d 0 := by
  apply parts_transpose
  intro i
  simp [atPart]
  ext a b
  rfl

lemma rotated_parts (a : Fin 3) :
    parts (atPart d a) 1 = parts d a ∧ parts (atPart d a) 2 = parts d (a+1) ∧
      parts (atPart d a) 0 = parts d (a+1+1) := by
  refine ⟨?_,?_,?_⟩ <;> ext S <;> rw [mem_parts, mem_parts]
  · rfl
  · rw [atPart_next]; rfl
  · rw [atPart_next, atPart_next]; rfl

/-- Apply the geometric assumptions in each of the six possible orientations. -/
def Data : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (flip (atPart d a))

variable {d}

/-- The final size-four estimate in the combinatorial rules. -/
theorem few [CharZero K] (h : Data d) (a b : Fin 3) (hab : a ≠ b)
    (hc : (parts d b).card = 4) :
    ((parts d a).filter fun X => (neighbors X (parts d b)).card = 2).card ≤ 2 := by
  obtain ⟨hs,ht,hu⟩ := rotated_parts d a
  obtain rfl | rfl : b = a+1 ∨ b = a+1+1 := by omega
  · have hh := few_forward (h a).1
    unfold two at hh
    rw [hs,ht] at hh
    exact hh hc
  · have hh := few_forward (h a).2
    unfold two at hh
    rw [flip_source, flip_target, hs, hu] at hh
    exact hh hc

end Orientations
end
end MatrixAlgebras.R017773.Few

