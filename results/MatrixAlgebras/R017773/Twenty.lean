import MatrixAlgebras.R017773.Near
import MatrixAlgebras.R017773.LineGeneric

/-!
Unconditional lower bound twenty by the two conductors. At length
nineteen the first conductor has dimension at least three and grows
by at most one dimension. The resulting line-supported test needs
three labels. The shortened conductor estimate permits only two.
-/

namespace MatrixAlgebras.R017773.Twenty
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
noncomputable section
variable {K : Type*} [Field K] [Infinite K] {r : ℕ}
variable (d : SquareAlgorithm K r)

/-- The shortened bound improves by two labels at length nineteen. -/
theorem rows (size : r ≤ 19) (s : Vec 3 K) (hs : s ≠ 0) (I : Support r)
    (h : ∀ i ∈ I, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = 0) : I.card ≤ 2 := by
  obtain ⟨P,_⟩ := Line.generic d hs hs
  apply le_trans (card_le_card (Line.removed P h))
  have h₁ := P.conductors
  have h₂ := P.shrink
  have h₃ := P.physical
  have h₄ := P.h_dim
  have h₅ := P.b_large
  have h₆ : P.J.card + P.Jᶜ.card = r := by simp
  have h₇ := P.g_rows
  have h₈ := P.cost
  omega

theorem columns (size : r ≤ 19) (s : Vec 3 K) (hs : s ≠ 0) (I : Support r)
    (h : ∀ i ∈ I, ∀ z, U d i *ᵥ z ∈ K ∙ s) : I.card ≤ 2 := by
  let d' := cycle (cycle (Few.flip d))
  have eq (i) : U d' i = (U d i)ᵀ := by
    unfold d'
    rw [cycle_U,cycle_V]
    ext a b
    rfl
  apply rows d' size s hs I
  intro i hi z hz
  rw [eq,Matrix.mulVec_transpose]
  funext b
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h i hi (Pi.single b 1))
  have zero : z ⬝ᵥ (U d i *ᵥ Pi.single b 1) = 0 := by
    rw [← hc,dotProduct_smul,dotProduct_comm,hz,smul_zero]
  rw [dotProduct_mulVec,dotProduct_single_one] at zero
  exact zero

theorem no_single (size : r ≤ 19) (v : Vec 3 K) (hv : Generic d v) :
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
  have hu := columns d size x hnon F (fun j hj => single_test hv ht hx j ((hf j).mp hj))
  omega

include d in
theorem length (min : tensorRank (Tensor.matMul (R := K) 3 3 3) = r) : 20 ≤ r := by
  by_contra! size
  obtain ⟨v,hv,cov,reg⟩ := exists_regular d
  have hp := Nineteen.nonzero d v min hv
  have hu := Five.strict d v (by omega) hv.1 reg cov
  have hz := second_growth d v hv.1 hp cov
  have hl := TwoConductors.bound d v
  exact no_single d (by omega) v hv (Near.single d v (by omega) hv hp (by omega) (by omega))

theorem lower_bound (K : Type*) [Field K] [Infinite K] :
    20 ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) := by
  obtain ⟨d⟩ := tensorRank_le_iff.mp (le_refl (tensorRank (Tensor.matMul (R := K) 3 3 3)))
  exact length d rfl

theorem charZero (K : Type*) [Field K] [CharZero K] :
    20 ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact lower_bound K

end
end MatrixAlgebras.R017773.Twenty

