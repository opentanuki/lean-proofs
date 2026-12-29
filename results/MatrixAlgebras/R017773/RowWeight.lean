import MatrixAlgebras.R017773.RowDirections

/-! The four-label line bound drops to three when the labels
themselves support a relation on the projected products. This uses
the two-test argument of RectRepeated with one coordinate removed. -/
namespace MatrixAlgebras.R017773.RowRank
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
open MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.RectCut
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
variable {I G : Support 21} {a : Vec 3 K} (M : EraseB d s I)

include M in
lemma local_five (ha : a ≠ 0)
    {t r : Vec 3 K} (ht : RectCut.Local P I G a t) (hr : RectCut.Local P I G a r)
    (nt : t ≠ 0) (nr : r ∉ K ∙ t)
    {w : Fin 21 → K} (rel : w ∈ Rel d s) (supp : ∀ i, i ∈ G ↔ w i ≠ 0)
    (hG : G.Nonempty) : 5 ≤ G.card := by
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
  obtain ⟨j,hj⟩ := hG
  have inj' (z : Vec 2 K × Vec 2 K) (hz : ∀ i ∈ G.erase j, f i z = 0) : z = 0 := by
    apply inj
    intro i hi
    by_cases e : i = j
    · subst i
      have eq : (∑ k, f k z * w k) = 0 := by
        have h := congrArg₂ (· + ·)
          (rel.2 u _ (column S z.1) (vecMulVec a t))
          (rel.2 u _ (column S z.2) (vecMulVec a r))
        rw [← sum_add_distrib,add_zero] at h
        refine Eq.trans (sum_congr rfl ?_) h
        intro k _
        change ((u ⬝ᵥ point d (S.into *ᵥ z.1) k) * gamma d k (vecMulVec a t) +
          (u ⬝ᵥ point d (S.into *ᵥ z.2) k) * gamma d k (vecMulVec a r)) * w k = _
        ring
      rw [sum_eq_single_of_mem j (mem_univ _)] at eq
      · exact (mul_eq_zero.mp eq).resolve_right ((supp j).mp hj)
      intro k _ nk
      by_cases hk : k ∈ G
      · rw [hz k (mem_erase.mpr ⟨nk,hk⟩),zero_mul]
      rw [not_ne_iff.mp (mt (supp k).mpr hk),mul_zero]
    exact hz i (mem_erase.mpr ⟨e,hi⟩)
  obtain ⟨J,sub,n,_⟩ := exists_eval_basis_in _ _ inj'
  have h := card_le_card sub
  rw [n,card_erase_of_mem hj] at h
  simp [Vec,Module.finrank_prod] at h
  omega

include M in
theorem no_block (ha : a ≠ 0) (size : (P.J \ I).card = 16)
    (sub : G ⊆ P.J \ I) (hg : G.card = 4) (gone : ∀ i ∈ G, Gone d s a i)
    {w : Fin 21 → K} (rel : w ∈ Rel d s) (supp : ∀ i, i ∈ G ↔ w i ≠ 0) : False := by
  let O := (P.J \ I) \ G
  have ho : O.card = 12 := by rw [show O = _ from rfl,card_sdiff_of_subset sub,size,hg]
  obtain ⟨i,hi,z,hz⟩ := exists_pivot d ha (O := O) (by omega)
  obtain ⟨N⟩ := erase_one hz
  obtain ⟨j,hj,r,ri,rj⟩ : ∃ j ∈ O, ∃ r, gammaForm d i (vecMulVec a r) = 0 ∧
      gammaForm d j (vecMulVec a r) ≠ 0 := by
    by_contra! vanish
    obtain ⟨x,hx,ax,_⟩ := common_kernel (row (W d i *ᵥ a)) (row (W d i *ᵥ a))
    obtain ⟨y,ay,ny⟩ := Internal.perpendicular (a := W d i *ᵥ a) hx
    have loc (t) (ht : (W d i *ᵥ a) ⬝ᵥ t = 0) : RectCut.Local P I G a t :=
      fun k hk => vanish k hk t (by rw [read_gamma,ht])
    have := local_five P M ha (loc _ ax) (loc _ ay) hx ny rel supp (card_pos.mp (by omega))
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

end MatrixAlgebras.R017773.RowRank
