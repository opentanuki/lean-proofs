import MatrixAlgebras.R017773.RectRepeated

/-!
Three proportional restrictions in the projected formula are
impossible. A single further equation kills them together, leaving
at most twelve labels for a five-dimensional output space.
-/
namespace MatrixAlgebras.R017773.RectCut
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.Few
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s a : Vec 3 K}
variable {I G : Support 21} (S : Axes s) (M : EraseB d s I)

def form (d : SquareAlgorithm K 21) (i : Fin 21) : Lift K →ₗ[K] K where
  toFun C := ∑ b : Fin 2, C b ⬝ᵥ (U d i *ᵥ (S.into *ᵥ Pi.single b 1))
  map_add' C L := by
    change (∑ b : Fin 2, (C b + L b) ⬝ᵥ _) = _
    simp only [add_dotProduct,sum_add_distrib]
  map_smul' t C := by
    change (∑ b : Fin 2, (t • C b) ⬝ᵥ _) = _
    simp only [smul_dotProduct,smul_sum,RingHom.id_apply]

def left (a : Fin 2) : Vec 3 K →ₗ[K] Mat K where
  toFun z := vecMulVec z (S.back a)
  map_add' z w := by ext; simp [vecMulVec_apply,add_mul]
  map_smul' t z := by ext; simp [vecMulVec_apply,mul_assoc]

def block (i : Fin 21) : Lift K :=
  of fun a e => beta d (M.edit (left S a (Pi.single e 1))) i

lemma block_eq (i : Fin 21) (a : Fin 2) (z : Vec 3 K) :
    (block S M i *ᵥ z) a = beta d (M.edit (left S a z)) i := by
  have eq : z = ∑ e, z e • Pi.single e (1 : K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change (∑ e, betaForm d i (M.edit (left S a (Pi.single e 1))) * z e) =
    betaForm d i (M.edit (left S a z))
  conv_rhs => rw [eq,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,map_smul,map_smul,smul_eq_mul,mul_comm]

lemma dual_eq (a b : Fin 2) (z : Vec 3 K) :
    M.edit (left S a z) *ᵥ (S.into *ᵥ Pi.single b 1) = (if a = b then 1 else (0 : K)) • z := by
  have h : S.back a ⬝ᵥ (S.into *ᵥ Pi.single b 1) = if a = b then 1 else 0 := by
    change (S.back *ᵥ (S.into *ᵥ Pi.single b 1)) a = _
    rw [mulVec_mulVec,S.dual,one_mulVec,Pi.single_apply]
  rw [M.preserve _ _ (column S _)]
  change vecMulVec z (S.back a) *ᵥ _ = _
  rw [Frame.outer_mulVec,h]

lemma full_eval (a : Fin 2) (z : Vec 3 K) (B : Mat K) (C : Lift K) :
    (∑ i, (block S M i *ᵥ z) a * gammaForm d i B * form S d i C) =
      (C *ᵥ (B *ᵥ z)) a := by
  change (∑ i, (block S M i *ᵥ z) a * gammaForm d i B *
    ∑ b : Fin 2, C b ⬝ᵥ (U d i *ᵥ (S.into *ᵥ Pi.single b 1))) = _
  simp_rw [block_eq,mul_sum]
  rw [sum_comm]
  have eq (b : Fin 2) :
      (∑ i, beta d (M.edit (left S a z)) i * gammaForm d i B *
        (C b ⬝ᵥ (U d i *ᵥ (S.into *ᵥ Pi.single b 1)))) =
      C b ⬝ᵥ (B *ᵥ ((if a = b then 1 else (0 : K)) • z)) := by
    rw [← dual_eq,← Internal.pair (d := d) (I := univ) (C := B) (fun i hi => (hi (mem_univ _)).elim)]
    exact sum_congr rfl fun _ _ => by rw [mul_comm,← mul_assoc]; rfl
  simp_rw [eq]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · rw [ite_eq_left rfl,one_smul]; rfl
  intro b _ ne
  rw [ite_eq_right (Ne.symm ne),zero_smul,mulVec_zero,dotProduct_zero]

lemma five (L : Lift K →ₗ[K] K) : 5 ≤ Module.finrank K L.ker := by
  have h := L.finrank_range_add_finrank_ker
  have g := Submodule.finrank_le L.range
  rw [Module.finrank_self] at g
  rw [show Module.finrank K (Lift K) = 6 by simp [Lift,Module.finrank_matrix]] at h
  omega

lemma full_five (L : Lift K →ₗ[K] K) (B : Mat K)
    (zero : ∀ C : ↥L.ker, ∀ z, C.val *ᵥ (B *ᵥ z) = 0) : B = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  by_contra ne
  let v := B *ᵥ Pi.single i 1
  obtain ⟨t,ht⟩ := Joint.normalize ne
  let f : Lift K →ₗ[K] Vec 2 K := {
    toFun C := C *ᵥ v
    map_add' _ _ := add_mulVec _ _ _
    map_smul' _ _ := smul_mulVec _ _ _ }
  have sur : Function.Surjective f := fun x => ⟨vecMulVec x t,by
    change vecMulVec x t *ᵥ v = _
    rw [Rect.outer,show t ⬝ᵥ v = 1 from ht,one_smul]⟩
  have sub : L.ker ≤ f.ker := fun C h => zero ⟨C,h⟩ (Pi.single i 1)
  have le := (five L).trans (Submodule.finrank_mono sub)
  have eq := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,show Module.finrank K (Lift K) = 6 by simp [Lift,Module.finrank_matrix]] at eq
  omega

include M in
theorem thirteen [Infinite K] (L : Lift K →ₗ[K] K)
    (h : ∀ i ∉ G, i ∈ I ∨ ∀ C ∈ L.ker, form S d i C = 0) : 13 ≤ G.card := by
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
  exact P.thirteen (five L)

variable (P : Setup d s)

include M in
theorem no_proportional [Infinite K] (size : (P.J \ I).card = 15)
    (sub : G ⊆ P.J \ I) (hg : G.card = 3) (j : Fin 21)
    (prop : ∀ i ∈ G, ∃ t : K, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = t • (U d j *ᵥ z)) : False := by
  obtain ⟨R⟩ := axes (s := s)
  have le := thirteen R M (G := (P.J \ I) \ G) (form R d j) (by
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
  rw [card_sdiff_of_subset sub,size,hg] at le
  omega

end
end MatrixAlgebras.R017773.RectCut
