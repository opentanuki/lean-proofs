import MatrixAlgebras.R017773.CommonColumn

/-! The four-target estimate from sampled identities and the two-coordinate
bound, without a line capacity hypothesis. -/
namespace MatrixAlgebras.R017773.CommonTrace
open OpenTanuki Finset Matrix MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.AtomGraph
open MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.CommonColumn

noncomputable section
variable {K : Type*} [Field K] {D : SquareAlgorithm K 21} {X Y : Support 21}

section Trace
variable [CharZero K]

/-- The single labels of all *other* degree-two sources have a common
column direction. The trace argument does not require the spare group
to differ from a basis direction. -/
theorem other (hc : (parts D 2).card = 4) (hx : X ∈ two D) (S : Single D X)
    (P : Alignment.Projection S.E) :
    ∃ a : Vec 3 K, ∀ Y ∈ two D, X ≠ Y → ∀ T : Single D Y, T.E.z T.label ∈ K ∙ a := by
  obtain ⟨hX,hd⟩ := mem_filter.mp hx
  have he := Extras.unused_size P.profile (by decide : (1 : Fin 3) ≠ 2) hX
  rw [hc] at he
  obtain ⟨G,hG⟩ := card_eq_one.mp he
  have hg : G ∈ P.profile.groups \ Extras.used X (parts D 2) := by simp [hG]
  have hg3 := Extras.unused_three P.profile (by decide : (1 : Fin 3) ≠ 2) hX (by omega) hd hg
  obtain ⟨a,s,w,L,_⟩ := P.geom.triple G (mem_sdiff.mp hg).1 hg3
  obtain ⟨H⟩ := Alignment.build_profile P hX hc hd hG
  obtain ⟨rec⟩ := Conic.reconstruct P.plane H
  refine ⟨a,?_⟩
  intro Y hy hne T
  have hnot : T.label.val ∉ X := fun h =>
    hne (parts_separate D 1 X hX Y (mem_filter.mp hy).1
      ⟨T.label.val,mem_inter.mpr ⟨h,T.label.property⟩⟩)
  have hu : (U D T.label.val).rank ≤ 1 := by
    rw [T.E.first]; exact rank_vecMulVec_le _ _
  have hw : (W D T.label.val).rank ≤ 1 := by
    have hn := mem_nonZeroDivisors_of_ne_zero ((T.supp _).mp T.label.property)
    rw [← rank_smul_of_mem_nonZeroDivisors _ hn, T.E.last]
    exact rank_vecMulVec_le _ _
  have hmem := force_group rec hnot T.outside hu hw
  obtain ⟨z,hz,hn⟩ := Alignment.nonzero_input P _ hnot
  have hl := Extras.slice_line S.E L T.label.val hmem z hz
  have hm := Extras.reverse_line hn
    (show U D T.label.val *ᵥ z ∈ K ∙ T.E.z T.label by
      rw [T.E.first,Frame.outer_mulVec]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact Submodule.mem_span_singleton_trans hm hl

def Oriented (D : SquareAlgorithm K 21) : Prop :=
  (parts D 2).card = 4 → External.Two (flip D) ∧
    ∀ X ∈ two D, ∀ S : Single D X, Nonempty (Linearize.Setup S.E)

omit [CharZero K] in
lemma kill {R : Support 21} (W' : Single D R) {z : Vec 3 K} (hl : z ∈ K ∙ W'.E.z W'.label)
    {i : Fin 21} (hi : i ∈ R) (hi' : i ∈ labels D 2) : W D i *ᵥ z = 0 := by
  let k : R := ⟨i,hi⟩
  have hne : k ≠ W'.label := by
    intro e
    apply W'.outside
    rw [← e]
    exact hi'
  have hu : W'.E.u k ⬝ᵥ W'.E.z W'.label = 0 :=
    (W'.E.dual k W'.label).trans (ite_eq_right hne)
  obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp hl
  have eq := congrArg (fun M => M *ᵥ z) (W'.E.last k)
  rw [smul_mulVec,Frame.outer_mulVec,← hc',dotProduct_smul,hu,smul_zero,zero_smul,hc'] at eq
  exact (smul_eq_zero.mp eq).resolve_left ((W'.supp _).mp hi)

theorem few_forward (hp : Projected D) (h : Oriented D) (hc : (parts D 2).card = 4) :
    (two D).card ≤ 2 := by
  by_contra! hn
  obtain ⟨cap,setup⟩ := h hc
  obtain ⟨X,hx,Y,hy,Z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  obtain ⟨S⟩ := single_of_two hx
  obtain ⟨T⟩ := single_of_two hy
  obtain ⟨P⟩ := setup X hx S
  obtain ⟨Q⟩ := setup Y hy T
  obtain ⟨a,ha⟩ := other hc hx S (Linearize.projection P)
  obtain ⟨b,hb⟩ := other hc hy T (Linearize.projection Q)
  obtain ⟨U'⟩ := single_of_two hz
  let z := U'.E.z U'.label
  have nz : z ≠ 0 := U'.E.z_ne _
  refine obstruction hp hn hc cap nz ?_
  intro R hr i hi hi'
  obtain ⟨W'⟩ := single_of_two hr
  have hl : z ∈ K ∙ W'.E.z W'.label := by
    by_cases he : X = R
    · subst R
      exact Submodule.mem_span_singleton_trans (hb Z hz hyz U')
        (Extras.reverse_line (W'.E.z_ne _) (hb X hx hxy.symm W'))
    · exact Submodule.mem_span_singleton_trans (ha Z hz hxz U')
        (Extras.reverse_line (W'.E.z_ne _) (ha R hr he W'))
  exact kill W' hl hi hi'

end Trace

section Reindex

/-- Projected profiles depend on the three parts only up to permutation. -/
theorem reindex {D' : SquareAlgorithm K 21} (hp : Projected D) (f : Fin 3 → Fin 3)
    (inj : Function.Injective f) (eq : ∀ a, parts D' a = parts D (f a)) : Projected D' := by
  intro a b hab X hx
  rw [eq] at hx ⊢
  exact hp _ _ (fun he => hab (inj he)) X hx

theorem projected_atPart (hp : Projected D) (a : Fin 3) : Projected (atPart D a) := by
  obtain ⟨h₁,h₂,h₀⟩ := rotated_parts D a
  apply reindex hp (fun i => a + i + 2) (by intro i j he; dsimp only at he; omega)
  intro i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · rw [h₀]; congr 1; omega
  · rw [h₁]; congr 1; omega
  · rw [h₂]; congr 1; omega

theorem flip_flip : flip (flip D) = D := by
  cases D
  simp [Few.flip, Function.comp_def, Tensor.rowMajorTranspose]

theorem projected_flip (hp : Projected D) : Projected (flip D) := by
  have h₀ := flip_target (flip D)
  rw [flip_flip] at h₀
  apply reindex hp (fun i => 2 - i) (by intro i j he; dsimp only at he; omega)
  intro i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact h₀.symm
  · exact flip_source _
  · exact flip_target _

end Reindex

def Data (D : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart D a) ∧ Oriented (flip (atPart D a))

theorem few [CharZero K] (hp : Projected D) (h : Data D) (a b : Fin 3) (hab : a ≠ b)
    (hc : (parts D b).card = 4) :
    ((parts D a).filter fun X => (neighbors X (parts D b)).card = 2).card ≤ 2 := by
  obtain ⟨hs,ht,hu⟩ := rotated_parts D a
  obtain rfl | rfl : b = a+1 ∨ b = a+1+1 := by omega
  · have hh := few_forward (projected_atPart hp a) (h a).1
    unfold two at hh
    rw [hs,ht] at hh
    exact hh hc
  · have hh := few_forward (projected_flip (projected_atPart hp a)) (h a).2
    unfold two at hh
    rw [flip_source, flip_target, hs, hu] at hh
    exact hh hc

end
end MatrixAlgebras.R017773.CommonTrace
