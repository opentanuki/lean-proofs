import MatrixAlgebras.R017773.FlagActive
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

variable [IsAlgClosed K]

omit [CompleteSpace K] [CharZero K] [IsAlgClosed K] in
lemma vanish_two (D : Direction d v) (i : Fin 21) :
    ∃ B C : ↥(Z d v), B ≠ 0 ∧ B.val.2 i = 0 ∧ C.val.2 i = 0 ∧
      ∀ a : K, C - a • B ≠ 0 := by
  have high := D.three
  obtain ⟨C,nc,hc⟩ := ZThree.vanishing d v {i} (by simp; omega)
  obtain ⟨j,hj⟩ := live D nc
  obtain ⟨B,nb,hb⟩ := ZThree.vanishing d v {i,j} (by
    have := card_insert_le i ({j} : Finset (Fin 21))
    simp only [card_singleton] at this
    omega)
  refine ⟨B,C,nb,hb i (by simp),hc i (by simp),fun a h => ?_⟩
  have e := congrArg (ZThree.label d v j) h
  change C.val.2 j - a * B.val.2 j = 0 at e
  rw [hb j (by simp),mul_zero,sub_zero] at e
  exact hj e

lemma small_output (D : Direction d v) (E : Direction (rev d) f)
    (fv : f ⬝ᵥ v = 0) (hs : Stable d v) (Y : Exchange d v)
    (R : Relation d v) (i : Fin 21) : (W d i).rank ≤ 1 := by
  obtain ⟨B,C,nb,hb,hc,all⟩ := vanish_two D i
  have cols := MatrixAlgebras.R017773.Flags.column D R (onto_system D hs Y R)
  have le := intersect (value R B) (value R C) (five R) (output_surj D R cols nb)
    (fun a => by rw [← combination]; exact output_surj D R cols (all a))
  let J := (value R B).ker ⊓ (value R C).ker
  obtain ⟨T,nt⟩ := active D E fv hs i
  let e := (value R T).comp J.subtype
  have sub : Submodule.span K (Set.range (W d i).col) ≤ e.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    let w : ↥(A R).range := ⟨_,cols i a⟩
    have mem : w ∈ J := by
      constructor
      · change B.val.2 i • (W d i).col a = 0
        rw [hb,zero_smul]
      · change C.val.2 i • (W d i).col a = 0
        rw [hc,zero_smul]
    refine ⟨(T.val.2 i)⁻¹ • (⟨w,mem⟩ : ↥J),?_⟩
    rw [map_smul]
    exact inv_smul_smul₀ nt _
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono sub).trans (e.finrank_range_le.trans le)

theorem asymmetric (D : Direction d v) (E : Direction (rev d) f)
    (fv : f ⬝ᵥ v = 0) (hs : Stable d v) : Asymmetric d v := by
  intro B symm
  by_contra nz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  let Y : Exchange d v := ⟨B,symm,j,hj⟩
  have high := D.three
  obtain ⟨R⟩ := relation d v le_rfl D.nv D.nz D.cov hs (by omega)
  have bound : ∑ i, (W d i).rank ≤ ∑ _ : Fin 21, 1 :=
    sum_le_sum fun i _ => small_output D E fv hs Y R i
  have absurd := (cyclic_rank_sums d).2.2.trans bound
  simp at absurd

end
end MatrixAlgebras.R017773.Flags
