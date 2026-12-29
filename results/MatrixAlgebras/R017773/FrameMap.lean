import MatrixAlgebras.R017773.Axes

/-! Projective frame uniqueness with zero images allowed. Four C atoms
determine projective frames by the two-coordinate plane estimate. -/

namespace MatrixAlgebras.R017773.FrameMap
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few
noncomputable section
variable {K : Type*} [Field K] {ι : Type*}

/-- At most two members lie on any projective line. -/
def General (v : ι → Vec 3 K) : Prop :=
  ∀ z : Vec 3 K, z ≠ 0 → ∀ I : Finset ι, (∀ i ∈ I, v i ⬝ᵥ z = 0) → I.card ≤ 2

def Relates (v w : ι → Vec 3 K) (L : Mat K) : Prop :=
  ∀ i, v i ᵥ* L ∈ K ∙ w i

private def eval (v : Vec 3 K) : Vec 3 K →ₗ[K] K where
  toFun z := v ⬝ᵥ z
  map_add' := dotProduct_add v
  map_smul' c z := dotProduct_smul c v z

private theorem normal (v : ι → Vec 3 K) (I : Finset ι) (hs : I.card ≤ 2) :
    ∃ z : Vec 3 K, z ≠ 0 ∧ ∀ i ∈ I, v i ⬝ᵥ z = 0 := by
  by_contra h
  have kern (z) (hz : ∀ i ∈ I, eval (v i) z = 0) : z = 0 := by
    by_contra hz'
    exact h ⟨z,hz',hz⟩
  obtain ⟨S,hS,hc,_⟩ := exists_eval_basis_in I (fun i => eval (v i)) kern
  have hle := (card_le_card hS).trans hs
  rw [hc] at hle
  simp [Vec,Module.finrank_fintype_fun_eq_card] at hle

section Four
variable [Fintype ι] (hc : Fintype.card ι = 4)
variable {v w : ι → Vec 3 K} (hv : General v) (hw : General w)

include hv in
omit [Fintype ι] in
lemma detect {z : Vec 3 K} {I : Finset ι} (hI : I.card ≥ 3)
    (hz : ∀ i ∈ I, v i ⬝ᵥ z = 0) : z = 0 := by
  by_contra hn
  have := hv z hn I hz
  omega

include hc hv hw

/-- If the image of one frame member is zero, every image is zero. -/
theorem vanish {L : Mat K} (h : Relates v w L) (i : ι) (hi : v i ᵥ* L = 0) : L = 0 := by
  classical
  have all (j : ι) : v j ᵥ* L = 0 := by
    by_cases hj : j = i
    · exact hj ▸ hi
    let I := (univ.erase j).erase i
    have hI : I.card ≤ 2 := by
      unfold I
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩),
        card_erase_of_mem (mem_univ _),card_univ,hc]
    obtain ⟨z,hz,hperp⟩ := normal w I hI
    have nz : w j ⬝ᵥ z ≠ 0 := by
      intro e
      apply hz
      apply detect hw (I := univ.erase i)
      · rw [card_erase_of_mem (mem_univ _),card_univ,hc]
      intro k hk
      by_cases he : k = j
      · exact he ▸ e
      exact hperp k (mem_erase.mpr ⟨(mem_erase.mp hk).1,mem_erase.mpr ⟨he,mem_univ _⟩⟩)
    have hL : L *ᵥ z = 0 := by
      apply detect hv (I := univ.erase j)
      · rw [card_erase_of_mem (mem_univ _),card_univ,hc]
      intro k hk
      rw [Matrix.dotProduct_mulVec]
      by_cases he : k = i
      · rw [he,hi,zero_dotProduct]
      obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp (h k)
      rw [← hc',smul_dotProduct,hperp k (mem_erase.mpr ⟨he,hk⟩),smul_zero]
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h j)
    have eq : a * (w j ⬝ᵥ z) = 0 := by
      rw [← smul_eq_mul,← smul_dotProduct,ha,← Matrix.dotProduct_mulVec,hL,dotProduct_zero]
    rw [← ha,(mul_eq_zero.mp eq).resolve_right nz,zero_smul]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [zero_mulVec]
  apply detect hv (I := univ) (by rw [card_univ,hc]; decide)
  intro i _
  rw [Matrix.dotProduct_mulVec,all,zero_dotProduct]

/-- Any nonzero matrix relating the frames has full rank. -/
theorem full {L : Mat K} (h : Relates v w L) (hn : L ≠ 0) : L.rank = 3 := by
  have ker (z : Vec 3 K) (hz : L *ᵥ z = 0) : z = 0 := by
    apply detect hw (I := univ) (by rw [card_univ,hc]; decide)
    intro i _
    obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp (h i)
    have nz : c ≠ 0 := by
      intro e
      exact hn (vanish hc hv hw h i (by rw [← he,e,zero_smul]))
    apply (mul_eq_zero.mp (show c * (w i ⬝ᵥ z) = 0 from ?_)).resolve_left nz
    rw [← smul_eq_mul,← smul_dotProduct,he,← Matrix.dotProduct_mulVec,hz,dotProduct_zero]
  have inj : Function.Injective L.mulVec := by
    intro x y he
    exact sub_eq_zero.mp (ker _ (by rw [mulVec_sub,he,sub_self]))
  exact Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp inj)

/-- The same two frames determine the same projective matrix at both samples. -/
theorem unique {L M : Mat K} (h : Relates v w L) (g : Relates v w M)
    (hn : L ≠ 0) (gn : M ≠ 0) : ∃ c : K, c ≠ 0 ∧ M = c • L := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h i)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (g i)
  have hna : a ≠ 0 := by
    intro e
    exact hn (vanish hc hv hw h i (by rw [← ha,e,zero_smul]))
  have hnb : b ≠ 0 := by
    intro e
    exact gn (vanish hc hv hw g i (by rw [← hb,e,zero_smul]))
  refine ⟨b / a,div_ne_zero hnb hna,sub_eq_zero.mp ?_⟩
  apply vanish hc hv hw _ i
  · rw [vecMul_sub,vecMul_smul,← ha,← hb,smul_smul,div_mul_cancel₀ _ hna,sub_self]
  intro j
  rw [vecMul_sub,vecMul_smul]
  exact Submodule.sub_mem _ (g j) (Submodule.smul_mem _ _ (h j))

end Four

section Atoms
variable {d : SquareAlgorithm K 21}

abbrev Target (d : SquareAlgorithm K 21) := ↥(parts d 2)

structure Atoms (d : SquareAlgorithm K 21) where
  test : Target d → Mat K
  support : ∀ F : Target d, IsSupport (cycle d) (test F) F.val
  data : ∀ F : Target d, AtomData (cycle d) (test F) F.val

theorem atoms (d : SquareAlgorithm K 21) : Nonempty (Atoms d) := by
  have h (F : Target d) : ∃ C, IsSupport (cycle d) C F.val ∧
      Nonempty (AtomData (cycle d) C F.val) := Frame.c_data F.property
  choose t ht hd using h
  exact ⟨⟨t,ht,fun F => Classical.choice (hd F)⟩⟩

def Atoms.col (A : Atoms d) (F : Target d) := (A.data F).x
def Atoms.row (A : Atoms d) (F : Target d) := (A.data F).y

private theorem via_plane {d' : SquareAlgorithm K 21} {v : Target d → Vec 3 K}
    (cap : External.Two (flip d')) (he : parts d' 0 = parts d 2)
    (h : ∀ (F : Target d) z, v F ⬝ᵥ z = 0 → ∀ i ∈ F.val, W d' i *ᵥ z = 0) :
    General v := by
  intro z hn I hi
  obtain ⟨P,_,hle,hp⟩ := CommonColumn.plane cap hn
  have hs : I.image Subtype.val ⊆ P := by
    intro R hr
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hr
    by_contra hm
    have hR : F.val ∈ parts d' 0 := by rw [he]; exact F.property
    obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < F.val.card by
      rw [parts_triple d _ _ F.property]; decide)
    exact hp _ hR hm i hi' (h F z (hi F hF) i hi')
  have le := (card_le_card hs).trans hle
  rw [card_image_of_injective _ Subtype.val_injective] at le
  exact le

variable (A : Atoms d)

theorem columns (cap : External.Two d) : General A.col := by
  have he := flip_target (flip d)
  rw [CommonTrace.flip_flip] at he
  apply via_plane (d' := flip d) (by rw [CommonTrace.flip_flip]; exact cap) he.symm
  intro F z hz i hi
  have h := (A.data F).last ⟨i,hi⟩
  rw [cycle_W] at h
  have e : W (flip d) i = (U d i)ᵀ := rfl
  have hn := (A.support F i).mp hi
  apply (smul_eq_zero.mp (show beta (cycle d) (A.test F) i • (W (flip d) i *ᵥ z) = 0 from ?_)).resolve_left hn
  unfold Atoms.col at hz
  rw [e,← smul_mulVec,← transpose_smul,h,transpose_vecMulVec,Frame.outer_mulVec,hz,zero_smul]

theorem rows (cap : External.Two (flip (cycle (cycle d)))) : General A.row := by
  have he : parts (cycle (cycle d)) 0 = parts d 2 := by
    have h := (rotated_parts d 0).2.2
    simpa [atPart] using h
  apply via_plane cap he
  intro F z hz i hi
  have h := (A.data F).first ⟨i,hi⟩
  unfold Atoms.row at hz
  rw [cycle_W,h,Frame.outer_mulVec,hz,zero_smul]

def Planes (d : SquareAlgorithm K 21) : Prop :=
  External.Two d ∧ External.Two (flip (cycle (cycle d)))

end Atoms
end
end MatrixAlgebras.R017773.FrameMap
