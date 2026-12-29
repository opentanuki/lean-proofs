import MatrixAlgebras.R017773.FlagExtend
import MatrixAlgebras.R017773.FlagSpan
import MatrixAlgebras.R017773.Narrow
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Physical

/-- If a length-21 decomposition exists, some ready projection has
second conductor of dimension strictly below three. -/
theorem below_three_in [IsAlgClosed K] (d : SquareAlgorithm K 21)
    {G : SquareAlgorithm K 21 → Vec 3 K → Prop} (choice : Plenty G)
    (good : ∀ d v, G d v → Ready d v) :
    ∃ a : SquareAlgorithm K 21, ∃ v, G a v ∧ Module.finrank K (Z a v) < 3 := by
  by_contra! h
  obtain ⟨L,w,low,hL⟩ := fixed_space d choice (fun a x hx => ⟨good a x hx,h a x hx⟩)
  let A := pair d (coord 0) (coord 0)
  let M := L ⊔ A.range
  have ort (x f : Vec 3 K) (fx : f ⬝ᵥ x = 0) (T : Mat K) : pair d x f T ∈ M :=
    (show L ≤ M from le_sup_left) (extend d hL x f fx T)
  have full := total d (le_antisymm (tensorRank_le d) (TwentyOne.lower_bound K)) M
    (all_pairs d M ort le_sup_right)
  have size := Submodule.finrank_sup_add_finrank_inf_eq L A.range
  have small : Module.finrank K A.range ≤ 9 := A.finrank_range_le.trans (by
    simp [Mat,Module.finrank_matrix])
  change L ⊔ A.range = ⊤ at full
  rw [full,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at size
  omega

theorem below_three [IsAlgClosed K] (d : SquareAlgorithm K 21) :
    ∃ a : SquareAlgorithm K 21, ∃ v, Ready a v ∧ Module.finrank K (Z a v) < 3 :=
  below_three_in d (G := Ready) choose_open (fun _ _ h => h)

/-- Only the two positive first-conductor cases need to be ruled out. -/
theorem positive (d : SquareAlgorithm ℂ 21) :
    ∃ a : SquareAlgorithm ℂ 21, ∃ v, Ready a v ∧ Narrow.Nonplanar a v ∧
      ((Module.finrank ℂ (D a v) = 2 ∧ Module.finrank ℂ (E a v) = 4 ∧
        Module.finrank ℂ (Z a v) = 1) ∨
       (Module.finrank ℂ (D a v) = 3 ∧ Module.finrank ℂ (E a v) = 5 ∧
        Module.finrank ℂ (Z a v) = 0)) := by
  obtain ⟨a,x,hx,lt⟩ := below_three d
  obtain ⟨pat,np⟩ := (Narrow.every a).2.2.2 x hx
  refine ⟨a,x,hx,np,?_⟩
  exact Or.resolve_left pat fun e => lt.ne e.2.2

end
end MatrixAlgebras.R017773.Flags

