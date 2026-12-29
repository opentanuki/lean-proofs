import MatrixAlgebras.R017773.FlagAsym
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

omit [CharZero K] [CompleteSpace K] in
@[simp] lemma rev_rev (d : SquareAlgorithm K 21) : rev (rev d) = d := by
  cases d
  unfold rev cycle Few.flip
  congr 1 <;> funext i j <;>
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j <;>
    simp [Tensor.rowMajorTranspose]

omit [CharZero K] [CompleteSpace K] in
lemma pair_rev (d : SquareAlgorithm K 21) (v f : Vec 3 K) :
    (pair (rev d) f v).range = (pair d v f).range := by
  have eq (T : Mat K) : pair (rev d) f v Tᵀ = pair d v f T := by
    funext i
    change point (rev d) f i ⬝ᵥ (Tᵀ *ᵥ point (rev (rev d)) v i) =
      point d v i ⬝ᵥ (T *ᵥ point (rev d) f i)
    rw [rev_rev,dotProduct_mulVec,vecMul_transpose,dotProduct_comm]
  apply le_antisymm
  · rintro _ ⟨T,rfl⟩
    exact ⟨Tᵀ,by rw [← eq,transpose_transpose]⟩
  · rintro _ ⟨T,rfl⟩
    exact ⟨Tᵀ,eq T⟩

theorem incident [IsAlgClosed K] (D : Direction d v) (E : Direction (rev d) f)
    (fv : f ⬝ᵥ v = 0) (hs : Stable d v) (ht : Stable (rev d) f) :
    (mixed d v).range = (mixed (rev d) f).range := by
  have vf : v ⬝ᵥ f = 0 := (dotProduct_comm _ _).trans fv
  have G : Direction (rev (rev d)) v := by simpa
  rw [mixed_eq D E fv (asymmetric D E fv hs),mixed_eq E G vf (asymmetric E G vf ht),pair_rev]

end
end MatrixAlgebras.R017773.Flags

