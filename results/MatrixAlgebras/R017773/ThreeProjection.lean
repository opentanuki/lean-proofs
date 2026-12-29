import MatrixAlgebras.R017773.Lifting
import MatrixAlgebras.R017773.PairLines
namespace MatrixAlgebras.R017773.ThreeActive
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} {i j : Fin 21}

/-- A projected relation cannot be supported on one moving direction. -/
theorem moving_independent (R : Ready d v)
    {z : Vec 3 ℂ} (move : point d z i ∉ ℂ ∙ point d v i)
    {t : Fin 21 → ℂ} (kt : t ∈ (Lifting.eval d v).ker)
    (supp : ∀ j, t j ≠ 0 → point d v j ∈ ℂ ∙ point d v i) : t = 0 := by
  have min := le_antisymm (tensorRank_le d) (TwentyOne.lower_bound ℂ)
  obtain ⟨k,hk⟩ := nonzero_coord (R.nonzero i)
  have eq : ∑ j, t j • vecMulVec (d.a j) (d.b j) = 0 := by
    ext l m
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective l
    obtain ⟨⟨c,e⟩,rfl⟩ := finProdFinEquiv.surjective m
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,
      Matrix.zero_apply]
    have h : (∑ j, point d v j k * V d j c e * t j) = 0 :=
      congrArg (fun X : Triple ℂ => X c k e) (LinearMap.mem_ker.mp kt)
    apply mul_left_cancel₀ hk
    rw [mul_zero]
    calc
      _ = U d i a b * (∑ j, point d v j k * V d j c e * t j) := by
        rw [mul_sum,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        change point d v i k * (t j * (U d j a b * V d j c e)) = _
        by_cases ht : t j = 0
        · simp [ht]
        obtain ⟨x,hx⟩ := Submodule.mem_span_singleton.mp (supp j ht)
        rw [← PairLines.proportional R.stable (R.nonzero i) hx move,← hx]
        change point d v i k * (t j * (x * U d i a b * V d j c e)) =
          U d i a b * (x * point d v i k * V d j c e * t j)
        ring
      _ = 0 := by rw [h,mul_zero]
  exact funext (Fintype.linearIndependent_iff.mp (pair_independent d min) t eq)

lemma one (R : Ready d v) (five : Module.finrank ℂ (E d v) = 5) :
    Module.finrank ℂ (Lifting.eval d v).ker ≤ 1 := by
  have gt := Five.strict_physical d v le_rfl R.generic.1 R.regular R.covers
  have count := (Lifting.eval d v).finrank_range_add_finrank_ker
  rw [Lifting.eval_range,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at count
  rw [five] at gt
  omega

lemma low_of_fixed (R : Ready d v) (i : Fin 21) (h : ∀ w, point d w i ∈ ℂ ∙ point d v i) :
    (U d i).rank ≤ 1 := by
  rw [Matrix.rank_eq_finrank_span_cols,← finrank_span_singleton (K := ℂ) (R.nonzero i)]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  simpa [point] using h (Pi.single k 1)

end
end MatrixAlgebras.R017773.ThreeActive

