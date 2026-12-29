import MatrixAlgebras.R017773.ThreeGrowthDominantKernel

/-! In the fixed case, the simultaneous row alignments on active
labels define a proper space. Otherwise, at most eight labels have
square in the transformed tests. All other second matrices have
images in one line, which allows at most two more labels. -/
namespace MatrixAlgebras.R017773.FixedCase.Setup
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Exterior
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} (P : Setup d v)

lemma recover (i : Fin 21) (row : ∀ f, (f ᵥ* V d i) ᵥ* P.Q.A ∈ ℂ ∙ point d v i)
    (L : Mat ℂ →ₗ[ℂ] ℂ) (nz : L (square d v i) ≠ 0)
    (R : Submodule ℂ (Vec 3 ℂ)) (mem : value P.Q.A L (Five.Y d v i) ∈ R)
    (z : Vec 3 ℂ) : V d i *ᵥ z ∈ R := by
  obtain ⟨w,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.vecMul_injective_iff_isUnit.mp (Joint.bijective P.Q.inv).1) z
  have e : L (square d v i) • (V d i *ᵥ (P.Q.A *ᵥ w)) =
      (point d v i ⬝ᵥ w) • value P.Q.A L (Five.Y d v i) := by
    funext b
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (row (Pi.single b 1))
    rw [single_one_vecMul] at hc
    change c • point d v i = V d i b ᵥ* P.Q.A at hc
    change L (square d v i) * (V d i b ⬝ᵥ (P.Q.A *ᵥ w)) =
      (point d v i ⬝ᵥ w) * L (vecMulVec (point d v i) (V d i b) * P.Q.A)
    rw [dotProduct_mulVec,vecMulVec_mul,← hc,vecMulVec_smul,smul_dotProduct,
      map_smul,smul_eq_mul,smul_eq_mul]
    unfold square
    ring
  have m := R.smul_mem (point d v i ⬝ᵥ w) mem
  rw [← e] at m
  simpa [inv_smul_smul₀ nz] using R.smul_mem (L (square d v i))⁻¹ m

lemma two (R : Submodule ℂ (Vec 3 ℂ)) (mem : v ∈ R) (small : Module.finrank ℂ R ≤ 2)
    (outside : Outside d v) (J : Finset (Fin 21))
    (inside : ∀ i ∈ J, ∀ z, V d i *ᵥ z ∈ R) : J.card ≤ 2 := by
  have sub : images d J ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,z,rfl⟩
    exact inside i hi z
  have dim : Module.finrank ℂ (images d J) ≤ 1 := by
    by_contra! h
    have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
    have top := outside J (eq.symm ▸ mem)
    rw [← eq,top,finrank_top,show Module.finrank ℂ (Vec 3 ℂ) = 3 by simp [Vec]] at small
    omega
  obtain ⟨u,hu⟩ := finrank_le_one_iff.mp dim
  have line (i) (hi : i ∈ J) (z) : V d i *ᵥ z ∈ ℂ ∙ u.val := by
    have m : V d i *ᵥ z ∈ images d J := Submodule.subset_span
      (show ∃ k ∈ J, ∃ y, V d k *ᵥ y = V d i *ᵥ z from ⟨i,hi,z,rfl⟩)
    obtain ⟨c,hc⟩ := hu ⟨_,m⟩
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
  by_cases n : u.val = 0
  · obtain ⟨w,hw⟩ := (Narrow.every (cycle d)).2.2.1
    exact (Narrow.every (cycle d)).2.1 w hw.generic.1 J fun i hi z =>
      Submodule.mem_span_singleton_trans (line i hi z) (by rw [n]; exact Submodule.zero_mem _)
  exact (Narrow.every (cycle d)).2.1 _ n J line

lemma no_total (all : ∀ f, ∀ i ∈ P.F.G, (f ᵥ* V d i) ᵥ* P.Q.A ∈ ℂ ∙ point d v i) :
    False := by
  classical
  obtain ⟨L,kill,vanish⟩ := P.separate_squares
  obtain ⟨R,mem,small,inside⟩ := P.plane all L kill
  let test := fun i => L (square d v i) = 0
  have h₁ := P.square_limit (P.F.G.filter test) (filter_subset _ _)
    (fun i hi => vanish i (mem_filter.mp hi).2)
  have h₂ := two R mem small P.F.R.outside (P.F.G.filter fun i => ¬ test i)
    (fun i hi => P.recover i (fun f => all f i (mem_filter.mp hi).1)
      L (mem_filter.mp hi).2 R (inside i (mem_filter.mp hi).1))
  have h₃ := card_filter_add_card_filter_not (s := P.F.G) test
  have h₄ := P.many
  omega

theorem dominant :
    ∃ k : Vec 3 ℂ, k ≠ 0 ∧ ∀ f : Vec 3 ℂ,
      (∀ i ∈ P.F.G, (f ᵥ* V d i) ᵥ* P.Q.A ∈ ℂ ∙ point d v i) → f ⬝ᵥ k = 0 := by
  let S : Submodule ℂ (Vec 3 ℂ) :=
    { carrier := {f | ∀ i ∈ P.F.G, (f ᵥ* V d i) ᵥ* P.Q.A ∈ ℂ ∙ point d v i}
      zero_mem' := by intro i _; simp
      add_mem' := by
        intro x y hx hy i hi
        rw [add_vecMul,add_vecMul]
        exact Submodule.add_mem _ (hx i hi) (hy i hi)
      smul_mem' := by
        intro c x hx i hi
        rw [smul_vecMul,smul_vecMul]
        exact Submodule.smul_mem _ _ (hx i hi) }
  obtain ⟨x,hx⟩ : ∃ x, x ∉ S := by
    by_contra! h
    exact P.no_total h
  obtain ⟨k,hk,plane⟩ := Exterior.separate hx
  exact ⟨k,fun e => hk (by rw [e,zero_dotProduct]),
    fun f hf => (dotProduct_comm _ _).trans (plane f hf)⟩

end
end MatrixAlgebras.R017773.FixedCase.Setup
