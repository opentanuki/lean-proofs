import MatrixAlgebras.R017773.Left
import MatrixAlgebras.R017773.LineCapacity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Unconditional lower bound twenty-one. For a hypothetical shortest
decomposition of length at most twenty, project at a generic v.
The two conductors satisfy d+z≥5, z≤2, e≤5. If z=2 then e≤4.
Thus d≥3 and e≤d+1. The line-supported test forced by this small
growth needs three labels, while line capacity leaves at most two.
-/

namespace MatrixAlgebras.R017773.TwentyOne
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
noncomputable section
variable {K : Type*} [Field K] [Infinite K] {r : ℕ}
variable (d : SquareAlgorithm K r)

theorem no_single (size : r ≤ 20) (v : Vec 3 K) (hv : Generic d v) :
    ¬ Near.Single d v := by
  classical
  rintro ⟨T,x,ht,hx⟩
  let F := univ.filter (fun i => gamma d i T ≠ 0)
  have hf (i) : i ∈ F ↔ gamma d i T ≠ 0 := by simp [F]
  obtain ⟨i,hi,hne⟩ := visible_label d ht hv.1
  have hnon : x ≠ 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hx i hi)
    exact fun h => hne (hc.symm.trans (by rw [h,smul_zero]))
  have hs : IsSupport (cycle d) T F := by
    intro j
    simpa [beta,gamma] using hf j
  have hl := slice_weight (cycle d) _ _ hs ht
  have hu := Line.columns d (by omega) hnon F
    (fun j hj => single_test hv ht hx j ((hf j).mp hj))
  omega

section
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [IsAlgClosed F]
variable (alg : SquareAlgorithm F r)

include alg in
theorem length (min : tensorRank (Tensor.matMul (R := F) 3 3 3) = r) : 21 ≤ r := by
  by_contra! h
  have size : r ≤ 20 := by omega
  obtain ⟨v,hv,cov,reg,hs⟩ := Quadrics.exists_stable alg
  have hp := Nineteen.nonzero alg v min hv
  have hu := Five.bound alg v (by omega) hv.1 reg cov
  have hz := Joint.second_small size hv.1 hp cov hs
  have hl := TwoConductors.bound alg v
  have small : Module.finrank F (E alg v) ≤ Module.finrank F (D alg v) + 1 := by
    by_cases two : 2 ≤ Module.finrank F (Z alg v)
    · have four := Left.four (by omega) hv.1 hp cov reg hs two
      omega
    · omega
  exact no_single alg size v hv (Near.single alg v (by omega) hv hp small (by omega))

theorem lower_bound (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    [CharZero F] [IsAlgClosed F] : 21 ≤ tensorRank (Tensor.matMul (R := F) 3 3 3) := by
  obtain ⟨alg⟩ := tensorRank_le_iff.mp (le_refl (tensorRank (Tensor.matMul (R := F) 3 3 3)))
  exact length alg rfl

end

theorem complex : 21 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) :=
  lower_bound ℂ

end
end MatrixAlgebras.R017773.TwentyOne

