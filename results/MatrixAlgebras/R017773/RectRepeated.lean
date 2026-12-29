import MatrixAlgebras.R017773.Rect
import MatrixAlgebras.R017773.RectSub

/-!
No column direction repeats three times in a fifteen-label
rectangular formula produced by projection and substitution.
-/
namespace MatrixAlgebras.R017773.RectCut
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.Few
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s a : Vec 3 K}
variable {I G : Support 21} (P : Setup d s) (M : EraseB d s I)

/-- A test supported on G after the initial substitution. -/
def Local (P : Setup d s) (I G : Support 21) (a t : Vec 3 K) : Prop :=
  ∀ i ∈ (P.J \ I) \ G, gamma d i (vecMulVec a t) = 0

lemma local_identity {t} (ht : Local P I G a t)
    (u : Vec 3 K) (hu : u ⬝ᵥ a = 1) (B : Mat K) {v : Vec 3 K} (hv : s ⬝ᵥ v = 0) :
    (∑ i ∈ G, (u ⬝ᵥ (U d i *ᵥ v)) * gamma d i (vecMulVec a t) * beta d (M.edit B) i) =
      t ⬝ᵥ (B *ᵥ v) := by
  have key := Internal.pair (d := d) (I := univ) (C := vecMulVec a t)
    (fun i hi => (hi (mem_univ _)).elim) u v (M.edit B)
  rw [M.preserve B v hv,Frame.outer_mulVec,dotProduct_smul,hu,smul_eq_mul,mul_one] at key
  rw [← key,← sum_subset (subset_univ G) (fun i _ hi => ?_)]
  · exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  by_cases h : i ∈ I
  · rw [M.zero _ i h,mul_zero,zero_mul]
  by_cases j : i ∈ P.J
  · rw [ht i (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨j,h⟩,hi⟩),mul_zero]
  change (u ⬝ᵥ TwoConductors.point d v i) * _ * _ = _
  rw [P.zero i j v hv,dotProduct_zero,zero_mul,zero_mul]

def contribution (d : SquareAlgorithm K 21) (a t u : Vec 3 K) (S : Axes s)
    (i : Fin 21) : Vec 2 K →ₗ[K] K where
  toFun z := (u ⬝ᵥ (U d i *ᵥ (S.into *ᵥ z))) * gamma d i (vecMulVec a t)
  map_add' v w := by rw [mulVec_add,mulVec_add,dotProduct_add,add_mul]
  map_smul' c z := by rw [mulVec_smul,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_assoc]; rfl

include M in
lemma local_four (ha : a ≠ 0)
    {t r : Vec 3 K} (ht : Local P I G a t) (hr : Local P I G a r)
    (nt : t ≠ 0) (nr : r ∉ K ∙ t) : 4 ≤ G.card := by
  obtain ⟨u,hu⟩ := Joint.normalize ha
  obtain ⟨S⟩ := axes (s := s)
  let f (i : Fin 21) : Vec 2 K × Vec 2 K →ₗ[K] K :=
    ((contribution d a t u S i).comp (LinearMap.fst _ _ _)) +
    ((contribution d a r u S i).comp (LinearMap.snd _ _ _))
  have inj (z : Vec 2 K × Vec 2 K) (hz : ∀ i ∈ G, f i z = 0) : z = 0 := by
    have eq (B : Mat K) :
        t ⬝ᵥ (B *ᵥ (S.into *ᵥ z.1)) + r ⬝ᵥ (B *ᵥ (S.into *ᵥ z.2)) = 0 := by
      rw [← local_identity P M ht _ hu B (column S z.1),
        ← local_identity P M hr _ hu B (column S z.2),← sum_add_distrib]
      exact sum_eq_zero fun i hi => by rw [← add_mul]; exact mul_eq_zero_of_left (hz i hi) _
    have sep (e : Vec 2 K) (h : S.into *ᵥ e = 0) : e = 0 := by
      have hh := congrArg (fun x => S.back *ᵥ x) h
      simpa [mulVec_mulVec,S.dual] using hh
    have n : r ≠ 0 := fun e => nr (by rw [e]; exact Submodule.zero_mem _)
    obtain ⟨x,xr,xt⟩ := Conductor.dual n (fun he => nr (Extras.reverse_line nt he))
    obtain ⟨y,yt,yr⟩ := Conductor.dual nt nr
    apply Prod.ext
    · apply sep z.1
      funext j
      have he := eq (vecMulVec x (Pi.single j 1))
      rw [Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_smul,dotProduct_smul,
        dotProduct_comm t x,dotProduct_comm r x,xt,xr,smul_zero,add_zero,
        smul_eq_mul,mul_one,single_dotProduct,one_mul] at he
      exact he
    · apply sep z.2
      funext j
      have he := eq (vecMulVec y (Pi.single j 1))
      rw [Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_smul,dotProduct_smul,
        dotProduct_comm t y,dotProduct_comm r y,yt,yr,smul_zero,zero_add,
        smul_eq_mul,mul_one,single_dotProduct,one_mul] at he
      exact he
  obtain ⟨J,sub,n,_⟩ := exists_eval_basis_in _ _ inj
  have h := card_le_card sub
  rw [n] at h
  simpa [Vec,Module.finrank_prod] using h

lemma read_gamma (d : SquareAlgorithm K 21) (i : Fin 21) (a t : Vec 3 K) :
    gammaForm d i (vecMulVec a t) = (W d i *ᵥ a) ⬝ᵥ t := by
  change gamma d i _ = _
  simp only [gamma,mulVec,dotProduct,vecMulVec_apply,sum_mul,mul_assoc]

lemma erase_two {i j : Fin 21} {r : Vec 3 K} (N : EraseC d a {i})
    (ri : gammaForm d i (vecMulVec a r) = 0) (rj : gammaForm d j (vecMulVec a r) ≠ 0) :
    Nonempty (EraseC d a {i,j}) := by
  let c := gammaForm d j (vecMulVec a r)
  let edit : Mat K →ₗ[K] Mat K :=
    { toFun := fun C => N.edit C - (gammaForm d j (N.edit C) / c) • vecMulVec a r
      map_add' := by intros; simp only [map_add,add_div,add_smul]; abel
      map_smul' := by intros; simp only [map_smul,RingHom.id_apply,smul_sub,
        smul_eq_mul,mul_smul,mul_div_assoc] }
  refine ⟨⟨edit,?_,?_⟩⟩
  · intro C u hu
    change u ᵥ* (N.edit C - (gammaForm d j (N.edit C) / c) • vecMulVec a r) = _
    rw [vecMul_sub,vecMul_smul,vecMul_vecMulVec,hu,zero_smul,smul_zero,sub_zero,N.preserve C u hu]
  · intro C k hk
    change gammaForm d k (N.edit C - (gammaForm d j (N.edit C) / c) • vecMulVec a r) = 0
    rcases mem_insert.mp hk with rfl|h
    · rw [map_sub,map_smul,ri,smul_zero,sub_zero]
      exact N.zero C _ (mem_singleton_self _)
    obtain rfl := mem_singleton.mp h
    unfold c
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ rj,sub_self]

include M in
theorem no_three [Infinite K] (ha : a ≠ 0) (size : (P.J \ I).card = 15)
    (sub : G ⊆ P.J \ I) (hg : G.card = 3) (gone : ∀ i ∈ G, Gone d s a i) : False := by
  let O := (P.J \ I) \ G
  have ho : O.card = 12 := by rw [show O = _ from rfl,card_sdiff_of_subset sub,size,hg]
  obtain ⟨i,hi,z,hz⟩ := exists_pivot d ha (O := O) (by omega)
  obtain ⟨N⟩ := erase_one hz
  obtain ⟨j,hj,r,ri,rj⟩ : ∃ j ∈ O, ∃ r, gammaForm d i (vecMulVec a r) = 0 ∧
      gammaForm d j (vecMulVec a r) ≠ 0 := by
    by_contra! vanish
    obtain ⟨x,hx,ax,_⟩ := common_kernel (row (W d i *ᵥ a)) (row (W d i *ᵥ a))
    obtain ⟨y,ay,ny⟩ := Internal.perpendicular (a := W d i *ᵥ a) hx
    have loc (t) (ht : (W d i *ᵥ a) ⬝ᵥ t = 0) : Local P I G a t :=
      fun k hk => vanish k hk t (by rw [read_gamma,ht])
    have := local_four P M ha (loc _ ax) (loc _ ay) hx ny
    omega
  have ne : i ≠ j := fun h => rj (h ▸ ri)
  obtain ⟨N'⟩ := erase_two N ri rj
  have hsub : {i,j} ⊆ O := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact hi
    obtain rfl := mem_singleton.mp h
    exact hj
  have bound := lower_bound (L := O \ {i,j}) M N' (Rect.eleven K) (by
    intro k hk
    by_cases e : k ∈ ({i,j} : Support 21)
    · exact Or.inr (Or.inr e)
    by_cases hI : k ∈ I
    · exact Or.inr (Or.inl hI)
    left
    by_cases hG : k ∈ G
    · exact gone _ hG
    have out : k ∉ P.J := fun h => hk (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,hI⟩,hG⟩,e⟩)
    intro v hv
    change TwoConductors.point d v k ∈ _
    rw [P.zero _ out v hv]
    exact Submodule.zero_mem _)
  rw [card_sdiff_of_subset hsub,ho,card_pair ne] at bound
  omega

end
end MatrixAlgebras.R017773.RectCut
