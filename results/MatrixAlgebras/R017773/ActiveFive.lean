import MatrixAlgebras.R017773.ActiveSlice
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v k : Vec 3 ℂ} (F : Pair d v)
variable {i : Fin 21}

lemma still_rows (Q : OneWord.Factor d v) (nk : k ≠ 0)
    (kill : ∀ i ∈ F.moving, point d k i = 0)
    (rows : ∀ i ∈ F.still, ∃ s ∈ RowSpace d (F.cluster i) F.moving k,
      s ≠ 0 ∧ GoodRow F i s ∧ s ᵥ* Q.A ∈ ℂ ∙ point d v i)
    {x : Vec 3 ℂ} (h : ∀ M ∈ F.movingSpan, M *ᵥ x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.vecMul_injective_iff_isUnit.mp (bijective Q.inv).1) x
  have zero (j) (hj : j ∈ F.still) : y ⬝ᵥ point d v j = 0 := by
    obtain ⟨s,hs,ns,_,mem⟩ := rows j hj
    have van := F.row_test hs.2 (F.cluster_dim hj) h
    rw [dotProduct_mulVec] at van
    have nz : s ᵥ* Q.A ≠ 0 := fun e => Q.inv ⟨s,ns,e⟩
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (Extras.reverse_line nz mem)
    rw [← ha,dotProduct_smul,dotProduct_comm y,van,smul_zero]
  have test := TwoImage.still_detect F nk kill (combine_test F.hb y)
    (fun j hj => (Near.eval_zero d v F.R.nonzero F.hb y j).mpr fun _ => zero j hj)
  have eq := F.inject F.hb F.nb (test.trans (map_zero _).symm)
  rw [eq,mulVec_zero]

lemma five_if_large (Q : OneWord.Factor d v) (nk : k ≠ 0)
    (kill : ∀ i ∈ F.moving, point d k i = 0)
    (rows : ∀ i ∈ F.still, ∃ s ∈ RowSpace d (F.cluster i) F.moving k,
      s ≠ 0 ∧ GoodRow F i s ∧ s ᵥ* Q.A ∈ ℂ ∙ point d v i) (hi : i ∈ F.still)
    (big : 2 ≤ Module.finrank ℂ (RowSpace d (F.cluster i) F.moving k)) :
    5 ≤ Module.finrank ℂ F.movingSpan := by
  by_contra! small
  let L := RowSpace d (F.cluster i) F.moving k
  let T := VS d (F.cluster i) ⊔ F.movingSpan
  have le : Module.finrank ℂ T ≤ 6 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (VS d (F.cluster i)) F.movingSpan
    have l := F.cluster_dim hi
    unfold T
    omega
  have sub := rows_equal L T (fun s hs => hs.2) big le
  have low : L ≠ ⊤ := by
    intro e
    have h : Module.finrank ℂ L ≤ 2 := F.two_rows hi nk
    rw [e,finrank_top,show Module.finrank ℂ (Vec 3 ℂ) = 3 by simp [Vec]] at h
    omega
  obtain ⟨w,hw⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr low)
  obtain ⟨x,hx,van⟩ := Exterior.separate hw.2
  have eq : x = 0 := by
    apply F.still_rows Q nk kill rows
    intro M hm
    funext a
    exact (dotProduct_comm _ _).trans
      (van (M a) (sub M ((show F.movingSpan ≤ T from le_sup_right) hm) a))
  exact hx (by rw [eq,zero_dotProduct])

end
end MatrixAlgebras.R017773.CubicCode.Pair

