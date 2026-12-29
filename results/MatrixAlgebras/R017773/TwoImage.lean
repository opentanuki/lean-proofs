import MatrixAlgebras.R017773.TwoPlane

/-! A dichotomy for the two-dimensional first conductor. Either the
second conductor supplies an invertible joint symmetrizer and is
factored, or the first conductor contains a word with a common row. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}
variable (R : Ready d v) (hd : Module.finrank K (D d v) = 2)
variable (non : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C)
variable [IsAlgClosed K]

include R hd non in
lemma small (hb : B ∈ P (E d v)) (inv : ¬ Singular B) :
    Module.finrank K (P (E d v)) ≤ 1 := by
  by_contra! h
  obtain ⟨T,hT,nT,hS⟩ := Joint.singular_of_two (P (E d v)) h
  exact invertible_case R hd non hb inv hT nT hS

include R hd non in
theorem unique (Q : OneWord.Factor d v) : ∀ A ∈ P (E d v), A ∈ K ∙ Q.A := by
  have nz : Q.A ≠ 0 := by
    intro h
    exact Q.inv ⟨_,R.generic.1,by rw [h,vecMul_zero]⟩
  have eq : K ∙ Q.A = P (E d v) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr Q.valid)
    · rw [finrank_span_singleton nz]
      exact small R hd non Q.valid Q.inv
  rw [eq]
  exact fun _ h => h

theorem classify (R : Ready d v) (hd : Module.finrank K (D d v) = 2)
    (hz : Module.finrank K (Z d v) = 1)
    (non : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C) :
    Nonempty (OneWord.Factor d v) ∨ SingleRow d v := by
  have nz : Nontrivial ↥(Z d v) :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank K (Z d v) by omega)
  obtain ⟨B,hb⟩ := exists_ne (0 : ↥(Z d v))
  have hv := R.generic.1
  have hp := R.nonzero
  have cov := R.covers
  have detect : Detects (E d v) := by
    intro u hu
    by_contra! h
    have zero : (second_product d v u B).val = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [zero_mulVec]
      exact (Left.applied d v B (Pi.single j 1) u).symm.trans (h _ (Left.lift_mem d v B _))
    apply hb
    apply second_zero d v cov hp hu
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v u B).val = 0
    rw [zero,map_zero]
  by_cases sing : ∀ A ∈ P (E d v), Singular A
  · obtain ⟨A,ha,u,q,hu,hq⟩ := two_images (OneWord.thick d v hv hp cov B hb) sing detect
    exact Or.inr (singular_case R hd non ha hu hq (sing A ha) detect)
  push Not at sing
  obtain ⟨M,hM,inv⟩ := sing
  left
  obtain ⟨A,ha,hu⟩ := detect _ hv
  have nz : A ≠ 0 := fun e => hu (by rw [e,zero_mulVec])
  have n := small R hd non hM inv
  have eq : K ∙ A = P (E d v) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha)
    · rw [finrank_span_singleton nz]; exact n
  have entry (j) : Left.lift d v B (Pi.single j 1) ∈ K ∙ A := by
    rw [eq]; exact Left.lift_mem _ _ _ _
  choose f hf using fun j => Submodule.mem_span_singleton.mp (entry j)
  have free (u) : (second_product d v u B).val = vecMulVec (A *ᵥ u) f := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Frame.outer_mulVec,dotProduct_single_one,← smul_mulVec,hf,Left.applied]
    rfl
  have nf : f ≠ 0 := by
    intro e
    apply hb
    apply second_zero d v cov hp hv
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v v B).val = 0
    simp [free,e]
  have kill : f ⬝ᵥ v = 0 := by
    have h : (second_product d v v B).val *ᵥ v = 0 := (second_product d v v B).property
    rw [free,Frame.outer_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_right hu
  refine ⟨⟨A,ha,invertible_case R hd non hM inv ha nz,f,nf,kill,B.val.2,?_⟩⟩
  intro i
  funext a
  let u : Vec 3 K := Pi.single a 1
  have he : beta d (second_product d v u B).val i = B.val.2 i * (u ⬝ᵥ point d v i) :=
    second_eval d v u i B
  rw [free,Frame.eval_row,dotProduct_mulVec] at he
  simpa [u,dotProduct_single,single_dotProduct] using he

end
end MatrixAlgebras.R017773.TwoImage
