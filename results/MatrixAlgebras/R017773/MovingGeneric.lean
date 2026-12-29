import MatrixAlgebras.R017773.MovingSpace
namespace MatrixAlgebras.R017773.Moving
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Col} {i j : Idx}

def Often (G : Col → Prop) : Prop :=
  ∀ O : Set Col, IsOpen O → O.Nonempty → ∃ W : Set Col, IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧
    ∀ z ∈ W, G z

lemma Often.mono {F G : Col → Prop} (h : Often F) (sub : ∀ z, F z → G z) : Often G := by
  intro O op ne
  obtain ⟨W,ow,nw,sw,all⟩ := h O op ne
  exact ⟨W,ow,nw,sw,fun z hz => sub z (all z hz)⟩

lemma Often.and {F G : Col → Prop} (hf : Often F) (hg : Often G) :
    Often (fun z => F z ∧ G z) := by
  intro O op ne
  obtain ⟨W,ow,nw,sw,all⟩ := hf O op ne
  obtain ⟨U,ou,nu,su,h⟩ := hg W ow nw
  exact ⟨U,ou,nu,su.trans sw,fun z hz => ⟨all z (su hz),h z hz⟩⟩

lemma often_all {ι : Type*} [Fintype ι] {G : ι → Col → Prop} (h : ∀ i, Often (G i)) :
    Often (fun z => ∀ i, G i z) := by
  classical
  have aux (I : Finset ι) : Often (fun z => ∀ i ∈ I, G i z) := by
    induction I using Finset.induction_on with
    | empty => exact fun O op ne => ⟨O,op,ne,Set.Subset.rfl,by simp⟩
    | @insert i I _ ih =>
      apply ((h i).and ih).mono
      intro z hz j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact hz.1
      · exact hz.2 j mem
  simpa using aux univ

lemma often_out (L : Space) (h : L ≠ ⊤) : Often (fun z => z ∉ L) := by
  intro O op ne
  exact ⟨O ∩ (↑L : Set Col)ᶜ,op.inter L.closed_of_finiteDimensional.isOpen_compl,
    dense_iff_inter_open.mp (Flags.avoid_dense L h) O op ne, Set.inter_subset_left,
    fun _ h => h.2⟩

def family (d : SquareAlgorithm ℂ 21) (i j l : Idx) : Col →ₗ[ℂ] Mat ℂ where
  toFun t := t 0 • (U d i)⁻¹ + t 1 • (U d j)⁻¹ + t 2 • (U d l)⁻¹
  map_add' t r := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' a t := by simp [mul_smul,smul_add]

def clean (d : SquareAlgorithm ℂ 21) (i j l : Idx) (v : Col) : Prop :=
  Function.Injective (U d i).mulVecLin → ∀ c, ¬ Thin (family d i j l c) v

lemma clean_often (d : SquareAlgorithm ℂ 21) (i j l : Idx) : Often (clean d i j l) := by
  by_cases h : Function.Injective (U d i).mulVecLin
  swap
  · exact fun O op ne => ⟨O,op,ne,Set.Subset.rfl,fun _ _ hi => (h hi).elim⟩
  have eq : family d i j l ![1,0,0] = (U d i)⁻¹ := by simp [family]
  have inj : Function.Injective (family d i j l ![1,0,0]).mulVecLin := by
    rw [eq]
    have det := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h)
    intro x y e
    have a := congrArg (fun w => U d i *ᵥ w) e
    simpa only [mulVecLin_apply,mulVec_mulVec,mul_nonsing_inv _ det,one_mulVec] using a
  obtain ⟨L,N,pl,pn,all⟩ := avoid _ _ inj
  exact ((often_out L pl).and (often_out N pn)).mono fun z hz _ c hc =>
    (all z c hc).elim hz.1 hz.2



def Out (d : SquareAlgorithm ℂ 21) (v : Col) : Prop :=
  ∀ i j l : Idx, ∀ a : Fin 3, v ∉ (ℂ ∙ ((U d i)⁻¹ *ᵥ (U d l).col a)) ⊔
      (ℂ ∙ ((U d j)⁻¹ *ᵥ (U d l).col a))

structure Good (d : SquareAlgorithm ℂ 21) (v : Col) : Prop where
  ready : Ready d v
  avoid : TwoImage.Avoid d v
  out : Out d v
  clean : ∀ i j l, Moving.clean d i j l v

lemma avoid_often (d : SquareAlgorithm ℂ 21) : Often (TwoImage.Avoid d) := by
  unfold TwoImage.Avoid
  apply often_all
  intro i
  apply often_all
  intro j
  let L := (U d i).mulVecLin.ker ⊔ (U d j).mulVecLin.ker
  by_cases h : L = ⊤
  · exact fun O op ne => ⟨O,op,ne,Set.Subset.rfl,fun _ _ _ => h⟩
  exact (often_out L h).mono fun _ hv hl => (hv hl).elim

theorem plenty : Flags.Plenty Good := by
  intro d O op ne
  have h₁ : Often (Out d) := by
    unfold Out
    exact often_all fun _ => often_all fun _ => often_all fun _ => often_all fun _ =>
      often_out _ (proper _ _)
  have h₂ : Often (fun z => ∀ i j l, clean d i j l z) :=
    often_all fun _ => often_all fun _ => often_all fun _ => clean_often _ _ _ _
  obtain ⟨W,ow,nw,sub,h⟩ := ((avoid_often d).and (h₁.and h₂)) O op ne
  obtain ⟨v,hv,hw⟩ := Flags.choose_open d W ow nw
  refine ⟨v,sub hv,?_⟩
  filter_upwards [hw,ow.mem_nhds hv] with w r mem
  exact ⟨r,(h w mem).1,(h w mem).2.1,(h w mem).2.2⟩

theorem necessary (d : SquareAlgorithm ℂ 21) :
    ∃ a : SquareAlgorithm ℂ 21, ∃ v, Good a v ∧ Narrow.Nonplanar a v ∧
      Module.finrank ℂ (D a v) = 2 ∧ Module.finrank ℂ (E a v) = 4 ∧ Module.finrank ℂ (Z a v) = 1 := by
  obtain ⟨a,x,g,lt⟩ := Flags.below_three_in d plenty (fun _ _ h => h.ready)
  obtain ⟨pat,np⟩ := (Narrow.every a).2.2.2 x g.ready
  refine ⟨a,x,g,np,?_⟩
  have := ThreeGrowth.no_three a x g.ready
  unfold Narrow.Pattern at pat
  omega

end
end MatrixAlgebras.R017773.Moving

