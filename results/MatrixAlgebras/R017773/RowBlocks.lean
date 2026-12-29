import MatrixAlgebras.R017773.RowRank

/-! A basis of at most three coordinates for the relation space
meets every nonempty block. Thus one block contains at least four
of the ten or more active labels. -/
namespace MatrixAlgebras.R017773.RowRank
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
open MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.RectCut
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
variable {x t : Vec 3 K}

lemma pivot (n : (retained d s).card = 18) :
    ∃ I ⊆ retained d s, I.card ≤ 3 ∧ ∀ w ∈ Rel d s, (∀ i ∈ I, w i = 0) → w = 0 := by
  let f (i : Fin 21) := (LinearMap.proj i).comp (Rel d s).subtype
  have inj (x : Rel d s) (h : ∀ i ∈ retained d s, f i x = 0) : x = 0 := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ retained d s
    · exact h i hi
    exact x.property.1 i hi
  obtain ⟨I,hi,sz,e,he⟩ := exists_eval_basis_in _ _ inj
  refine ⟨I,hi,sz.le.trans (bound n),fun w hw hw' => ?_⟩
  have h : e ⟨w,hw⟩ = 0 := by
    funext i
    rw [he]
    exact hw' _ i.property
  exact congrArg Subtype.val (e.injective (h.trans (map_zero _).symm))

lemma pick_row (rank : Module.finrank K P.Y = 2) (i : Fin 21) :
    ∃ t : Vec 3 K, P.rows t ≠ 0 ∧ beta d (vecMulVec t s) i = 0 := by
  let L := row (s ᵥ* V d i)
  have h := L.finrank_range_add_finrank_ker
  have he := P.rows.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le L.range
  rw [Module.finrank_self] at le
  by_contra! no
  have sub : L.ker ≤ P.rows.ker := by
    intro t ht
    by_contra h'
    exact no t h' (by rw [Frame.eval_row]; exact ht)
  have hl := Submodule.finrank_mono sub
  unfold Setup.Y at rank
  omega

variable {X : Support 21} {B : Mat K} (A : AtomData d B X) (P : Setup d A.y)

lemma zero_row (P : Setup d A.y) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    {i : Fin 21} (hi : i ∈ on d A.y) : (A.y ᵥ* V d i) ⬝ᵥ A.x = 0 := by
  have hj := active P i hi
  rw [complement A P hx] at hj
  rw [← Frame.eval_row,← A.test]
  exact not_ne_iff.mp (mt (hs i).mpr (mem_compl.mp hj))

lemma block_sub (hx : X ∈ parts d 1) (hs : IsSupport d B X) (nz : P.rows t ≠ 0)
    {i : Fin 21} (hi : i ∈ blockSet d A.y t) {u : Vec 3 K}
    (hu : beta d (vecMulVec u A.y) i = 0) : blockSet d A.y t ⊆ blockSet d A.y u := by
  obtain ⟨inT,it⟩ := (block_iff _ _).mp hi
  rw [Frame.eval_row] at it hu
  obtain ⟨a,b,rfl⟩ := plane_span ((on_iff _).mp inT).2 A.x_ne (away A P hs hx nz)
    (zero_row A P hx hs inT) it hu
  intro j hj
  obtain ⟨jn,jt⟩ := (block_iff _ _).mp hj
  rw [Frame.eval_row] at jt
  exact (block_iff _ _).mpr ⟨jn,by
    rw [Frame.eval_row,dotProduct_add,dotProduct_smul,dotProduct_smul,
      zero_row A P hx hs jn,jt,smul_zero,smul_zero,add_zero]⟩

lemma biggest (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (gen : General d A.y x) (split : ∀ t, mask d A.y x t ∈ Rel d A.y) :
    ∃ t, P.rows t ≠ 0 ∧ 4 ≤ (blockSet d A.y t).card := by
  classical
  have n : (retained d A.y).card = 18 := by
    rw [← P.retained_eq,complement A P hx,card_compl,Fintype.card_fin,parts_triple d _ _ hx]
  have m : 10 ≤ (on d A.y).card := by
    have h := off_size le_rfl d A.y_ne
    rw [on,card_sdiff_of_subset (show off d A.y ⊆ retained d A.y from filter_subset _ _),n]
    omega
  obtain ⟨I,_,hI,detect⟩ := pivot n
  choose t nt ht using pick_row P (row_rank A P hx hs)
  let G (i : Fin 21) := blockSet d A.y (t i)
  have sub : on d A.y ⊆ I.biUnion G := by
    intro i hi
    have exists_j : ∃ j ∈ I, j ∈ G i := by
      by_contra! all
      have eq := detect _ (split (t i)) fun j hj => ite_eq_right (all j hj)
      have hit : i ∈ blockSet d A.y (t i) := (block_iff _ _).mpr ⟨hi,ht _⟩
      apply gen i hi
      exact (ite_eq_left hit).symm.trans (congrFun eq i)
    obtain ⟨j,hj,hit⟩ := exists_j
    exact mem_biUnion.mpr ⟨j,hj,block_sub A P hx hs (nt i) hit (ht j)
      ((block_iff _ _).mpr ⟨hi,ht i⟩)⟩
  by_contra! small
  have le : (I.biUnion G).card ≤ I.card * 3 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ I, 3 := sum_le_sum fun i _ => Nat.le_of_lt_succ (small (t i) (nt i))
      _ = _ := by simp
  have := card_le_card sub
  omega

end
end MatrixAlgebras.R017773.RowRank
