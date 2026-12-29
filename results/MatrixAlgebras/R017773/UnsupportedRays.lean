import MatrixAlgebras.R017773.UnsupportedTriple
import MatrixAlgebras.R017773.RectHyperplane

/-! Three row pivots cover all directions on the nonzero row set.
After pivot deletion at least seven such labels survive. -/
namespace MatrixAlgebras.R017773.Unsupported
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.ProjectedStationary
open MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

lemma scaled (h : Free P) : P.Y.map P.scaled = P.G := by
  apply Submodule.eq_of_le_of_finrank_le P.scaled_le
  have inj : Function.Injective P.scaled := by
    intro a b h
    funext i
    exact mul_right_cancel₀ (P.generic _ i.property) (congrFun h i)
  have hi : Function.Injective (P.scaled.comp P.Y.subtype) := inj.comp P.Y.subtype_injective
  have hm := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at hm
  rw [hm,(saturated P h).1,three P h]

lemma scale_direction (h : Free P) (l : Vec 3 K) (x : Vec 3 K) :
    ∃ t : Vec 3 K, ∀ i : P.J, P.rows t i = (l ⬝ᵥ direction P i) * P.rows x i := by
  have mem : P.code x l ∈ P.Y.map P.scaled := by
    rw [scaled P h]
    exact P.code_le x ⟨l,rfl⟩
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := mem
  refine ⟨t,fun i => ?_⟩
  have he : P.rows t i * (P.u ⬝ᵥ point d P.v i.val) =
      (l ⬝ᵥ point d P.v i.val) * P.rows x i := by
    rw [P.row_apply x]
    exact congrFun ht i
  apply mul_right_cancel₀ (P.generic _ i.property)
  rw [he,direction,dotProduct_smul,smul_eq_mul]
  field_simp [P.generic _ i.property]

lemma separate (h : Free P) (i : P.J) (hi : i.val ∈ on d s)
    (G : Finset ↥P.J) : ∃ t : Vec 3 K, P.rows t i ≠ 0 ∧
      ∀ j ∈ G, direction P j ≠ direction P i → P.rows t j = 0 := by
  induction G using Finset.induction_on with
  | empty =>
    obtain ⟨j,hj⟩ := nonzero_coord ((on_iff _).mp hi).2
    refine ⟨Pi.single j 1,?_,by simp⟩
    change (s ᵥ* V d i.val) ⬝ᵥ Pi.single j 1 ≠ 0
    rwa [dotProduct_single_one]
  | @insert j G _ ih =>
    obtain ⟨t,ht,hg⟩ := ih
    by_cases he : direction P j = direction P i
    · refine ⟨t,ht,fun k hk hn => hg k ((mem_insert.mp hk).resolve_left ?_) hn⟩
      exact fun e => hn (e ▸ he)
    obtain ⟨a,ha⟩ := Function.ne_iff.mp he
    let l : Vec 3 K := Pi.single a 1 - direction P j a • P.u
    have eq (k : P.J) : l ⬝ᵥ direction P k = direction P k a - direction P j a := by
      unfold l
      rw [sub_dotProduct,single_dotProduct,one_mul,smul_dotProduct,ProjectedStationary.norm,smul_eq_mul,mul_one]
    obtain ⟨y,hy⟩ := scale_direction P h l t
    refine ⟨y,by rw [hy,eq]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) ht,?_⟩
    intro k hk hn
    rw [hy,eq]
    rcases mem_insert.mp hk with rfl|hk
    · rw [sub_self,zero_mul]
    rw [hg k hk hn,mul_zero]

lemma pivots (h : Free P) : ∃ I ⊆ P.J, I.card = 3 ∧ Nonempty (EraseB d s I) ∧
    ∀ i : P.J, i.val ∈ on d s →
      ∃ j : P.J, j.val ∈ I ∧ direction P j = direction P i := by
  have inj (x : ↥P.Y) (hx : ∀ j ∈ P.J, read P j x = 0) : x = 0 := by
    apply Subtype.ext
    funext i
    rw [← read_apply]
    exact hx i.val i.property
  obtain ⟨I,sub,size,e,he⟩ := exists_eval_basis_in _ _ inj
  refine ⟨I,sub,size.trans (three P h),erase_rows P sub e he,fun i hi => ?_⟩
  obtain ⟨t,ht,kill⟩ := separate P h i hi univ
  by_contra! hn
  let x : ↥P.Y := ⟨P.rows t,t,rfl⟩
  have hz : x = 0 := by
    apply e.injective
    rw [map_zero]
    funext j
    rw [he,read_apply P _ (sub j.property)]
    exact kill _ (mem_univ _) (hn _ j.property)
  exact ht (congrFun (congrArg Subtype.val hz) i)

structure Repeat (P : Setup d s) (I G : Support 21) : Prop where
  erase : Nonempty (EraseB d s I)
  size : (P.J \ I).card = 15
  sub : G ⊆ P.J \ I
  three : G.card = 3
  parallel : ∀ i ∈ G, ∀ j ∈ G, point d P.v i ∈ K ∙ point d P.v j

lemma repeated (h : Free P) : ∃ I G, Repeat P I G := by
  classical
  obtain ⟨I,sub,n,erase,cover⟩ := pivots P h
  let T := on d s \ I
  have big : 7 ≤ T.card := by
    have e := off_size le_rfl d P.ns
    have k := P.retained_eq
    have m := h.size
    have lo : 10 ≤ (on d s).card := by
      unfold on
      rw [← k]
      have := le_card_sdiff (off d s) P.J
      omega
    exact le_trans (by omega : 7 ≤ (on d s).card - I.card) (le_card_sdiff _ _)
  have inside : T ⊆ P.J \ I := by
    intro i hi
    rw [P.retained_eq]
    exact mem_sdiff.mpr ⟨((on_iff _).mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩
  let F (j : I) := T.filter (fun i => ∃ hi : i ∈ P.J,
    direction P (⟨j.val,sub j.property⟩) = direction P ⟨i,hi⟩)
  have less : T ⊆ univ.biUnion F := by
    intro i hi
    obtain ⟨j,hj,he⟩ := cover ⟨i,(mem_sdiff.mp (inside hi)).1⟩ (mem_sdiff.mp hi).1
    exact mem_biUnion.mpr ⟨⟨j.val,hj⟩,mem_univ _,mem_filter.mpr ⟨hi,_,he⟩⟩
  obtain ⟨j,hj⟩ : ∃ j : I, 3 ≤ (F j).card := by
    by_contra! small
    have le := (card_le_card less).trans (card_biUnion_le.trans
      (sum_le_sum (s := univ) (g := fun _ => 2) (fun i _ => Nat.le_of_lt_succ (small i))))
    rw [sum_const,card_univ,Fintype.card_coe,n,smul_eq_mul] at le
    omega
  obtain ⟨G,sG,nG⟩ := exists_subset_card_eq hj
  have all (k) (hk : k ∈ G) : point d P.v k ∈ K ∙ point d P.v j.val := by
    obtain ⟨_,hm⟩ := mem_filter.mp (sG hk)
    obtain ⟨h',he⟩ := hm
    have hh := ProjectedStationary.in_line P ⟨k,h'⟩
    rw [← he] at hh
    exact Submodule.mem_span_singleton_trans hh
      (Submodule.mem_span_singleton.mpr ⟨(P.u ⬝ᵥ point d P.v j.val)⁻¹,rfl⟩)
  refine ⟨I,G,erase,by rw [card_sdiff_of_subset sub,h.size,n],
    sG.trans ((filter_subset _ _).trans inside),nG,?_⟩
  exact fun i hi k hk => Submodule.mem_span_singleton_trans (all i hi)
    (Extras.reverse_line (P.active _ (mem_sdiff.mp
      (inside (mem_filter.mp (sG hk)).1)).1) (all k hk))

end
end MatrixAlgebras.R017773.Unsupported
