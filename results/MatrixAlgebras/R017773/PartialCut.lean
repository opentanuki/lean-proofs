import MatrixAlgebras.R017773.PartialFour
import MatrixAlgebras.R017773.ClassFlat
/-! Applying the fourteen-term bound after a row substitution. -/
namespace MatrixAlgebras.R017773.RectCut
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.Few
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s a : Vec 3 K}
variable {I G : Support 21} (S : Axes s) (M : EraseB d s I)

include M in
theorem fourteen [Infinite K] (L : Lift K →ₗ[K] K)
    (h : ∀ i ∉ G, i ∈ I ∨ ∀ C ∈ L.ker, form S d i C = 0) : 14 ≤ G.card := by
  let P : Rect.Model K (↥G) (↥L.ker) 3 := {
    U i := block S M i.val
    β i := gammaForm d i.val
    γ i := (form S d i.val).comp L.ker.subtype
    test := L.ker.subtype
    inj := L.ker.subtype_injective
    full := full_five L
    eval := by
      intro a z B C
      let f i := (block S M i *ᵥ z) a * gammaForm d i B * form S d i C.val
      change (∑ i : G, f i.val) = _
      rw [sum_coe_sort G f,sum_subset (subset_univ G) (fun i _ hi => ?_)]
      · exact full_eval S M a z B C.val
      unfold f
      rcases h i hi with ht|ht
      · rw [block_eq,M.zero _ i ht,zero_mul,zero_mul]
      · rw [ht _ C.property,mul_zero] }
  rw [← Fintype.card_coe]
  exact P.fourteen (five L)


variable (P : Setup d s)

include M in
theorem off_cost [Infinite K] (sub : G ⊆ P.J \ I) (j : Fin 21)
    (prop : ∀ i ∈ G, ∃ t : K, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = t • (U d j *ᵥ z)) :
    14 + G.card ≤ (P.J \ I).card := by
  obtain ⟨R⟩ := axes (s := s)
  have le := fourteen R M (G := (P.J \ I) \ G) (form R d j) (by
    intro i hi
    by_cases ht : i ∈ I
    · exact Or.inl ht
    right
    intro C hc
    by_cases hG : i ∈ G
    · obtain ⟨t,h⟩ := prop i hG
      have hzero : (∑ b : Fin 2, C b ⬝ᵥ (U d j *ᵥ (R.into *ᵥ Pi.single b 1))) = 0 := hc
      change (∑ b : Fin 2, C b ⬝ᵥ (U d i *ᵥ (R.into *ᵥ Pi.single b 1))) = 0
      simp_rw [fun b => h _ (column R (Pi.single b 1)),dotProduct_smul,← smul_sum,hzero,smul_zero]
    have hj : i ∉ P.J := fun e => hi (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,ht⟩,hG⟩)
    change (∑ b : Fin 2, C b ⬝ᵥ TwoConductors.point d (R.into *ᵥ Pi.single b 1) i) = 0
    exact sum_eq_zero fun b _ => by rw [P.zero i hj _ (column R _),dotProduct_zero])
  rw [card_sdiff_of_subset sub] at le
  omega

lemma pivotB (d : SquareAlgorithm K 21) (hs : s ≠ 0) (n : 9 ≤ G.card) :
    ∃ j ∈ G, Nonempty (RectCut.EraseB d s {j}) := by
  obtain ⟨j,hj,t,ht⟩ : ∃ j ∈ G, ∃ t : Vec 3 K, betaForm d j (vecMulVec t s) ≠ 0 := by
    by_contra! no
    have sub : G ⊆ Frame.labels (cycle d) s := by
      intro i hi
      apply Frame.mem_labels.mpr
      intro z
      have he : beta d (vecMulVec z s) i = 0 := no i hi z
      rw [Frame.eval_row,← dotProduct_mulVec] at he
      rw [cycle_U]
      exact he
    have le := (card_le_card sub).trans (Sections.eight le_rfl _ s hs)
    omega
  let c := betaForm d j (vecMulVec t s)
  let edit : Mat K →ₗ[K] Mat K := {
    toFun B := B - (betaForm d j B / c) • vecMulVec t s
    map_add' := by intros; simp only [map_add,add_div,add_smul]; abel
    map_smul' := by intros; simp only [map_smul,RingHom.id_apply,smul_sub,smul_eq_mul,
      mul_smul,mul_div_assoc] }
  refine ⟨j,hj,⟨edit,?_,?_⟩⟩
  · intro B z hz
    change (B - (betaForm d j B / c) • vecMulVec t s) *ᵥ z = _
    rw [sub_mulVec,smul_mulVec,Frame.outer_mulVec,hz,zero_smul,smul_zero,sub_zero]
  intro B i hi
  obtain rfl := mem_singleton.mp hi
  change betaForm d i (B - (betaForm d i B / c) • vecMulVec t s) = 0
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]


end
end MatrixAlgebras.R017773.RectCut

