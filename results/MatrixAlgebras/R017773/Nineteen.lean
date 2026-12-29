import MatrixAlgebras.R017773.Five

/-!
The conductor estimates already imply the unconditional lower bound
nineteen over every infinite field. All matrices are in the OpenTanuki
convention. A nonzero term condition is only used in a minimal formula.
-/

namespace MatrixAlgebras.R017773.Nineteen
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

lemma nonzero (min : tensorRank (Tensor.matMul (R := K) 3 3 3) = r)
    (hv : Generic d v) : ∀ i, point d v i ≠ 0 := by
  intro i hi
  have h := first_rank_pos d min i
  rw [hv.2.1 i hi,Matrix.rank_zero] at h
  exact Nat.lt_irrefl _ h

lemma first_le [Infinite K] (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) :
    Module.finrank K (D d v) ≤ Module.finrank K (E d v) := by
  let f := fun i => Placement.row (point d v i)
  have proper (i) : (f i).ker ≠ ⊤ := by
    intro h
    obtain ⟨a,ha⟩ := nonzero_coord (hp i)
    apply ha
    have hh : Pi.single a 1 ∈ (f i).ker := by rw [h]; exact Submodule.mem_top
    change point d v i ⬝ᵥ Pi.single a 1 = 0 at hh
    simpa using hh
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ proper
  let F := (first_product d v u).codRestrict (E d v)
    (fun C => combine_mem hv hp C.property (subset_univ _) u)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro C hc
    have hz : combine (C := C.val) u = 0 := congrArg Subtype.val hc
    apply Subtype.ext
    change C.val = 0
    by_contra hn
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
    obtain ⟨i,hi,_⟩ := visible_label d (show C.val a ≠ 0 from ha) hv
    apply hu i
    change point d v i ⬝ᵥ u = 0
    rw [dotProduct_comm]
    apply (combine_eval hp C.property u i ((mem_support d C i).mpr ⟨a,hi⟩)).mp
    simp [hz,gamma]
  exact LinearMap.finrank_le_finrank_of_injective inj

include d in
theorem length [Infinite K] (min : tensorRank (Tensor.matMul (R := K) 3 3 3) = r) :
    19 ≤ r := by
  obtain ⟨v,hv,cov⟩ := exists_both d
  have hp := nonzero d v min hv
  have h₁ := first_le d v hv.1 hp
  have h₂ := global_bound d v hv.1
  have h₃ := second_growth d v hv.1 hp cov
  have h₄ := TwoConductors.bound d v
  omega

theorem lower_bound (K : Type*) [Field K] [Infinite K] :
    19 ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) := by
  obtain ⟨d⟩ := tensorRank_le_iff.mp (le_refl (tensorRank (Tensor.matMul (R := K) 3 3 3)))
  exact length d rfl

end
end MatrixAlgebras.R017773.Nineteen

