import MatrixAlgebras.R017773.AtomFixed

/-! If there were four target atoms, their projective frames would
identify the two nonproportional operators. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
open MatrixAlgebras.R017773.FrameMap

def matrix (T : Op K) : Mat K := Matrix.of fun i j => T (Pi.single j 1) i

lemma matrix_eq (T : Op K) (u : Vec 3 K) : matrix T *ᵥ u = T u := by
  funext i
  change matrix T i ⬝ᵥ u = _
  rw [dotProduct_comm]
  exact (write T u i).symm

lemma operator_eq (Z : ↥P.Z) (u : Vec 3 K) (C : Mat K) (a : Fin 3) :
    (C *ᵥ operator P Q Z u) a = ∑ i : P.J, point d Q.v i.val a *
      (Z.val.2 i * (u ⬝ᵥ point d P.v i.val)) * gammaForm d i.val C := by
  simp_rw [← act_apply]
  exact (output P Q _ _ _).symm

lemma relates (E : FrameMap.Atoms d) (Z : ↥P.Z) :
    Relates E.row E.col (matrix (operator P Q Z)) := by
  intro F
  apply Extras.vector_in_line (E.data F).x_ne
  intro u hu
  rw [dotProduct_comm,← dotProduct_mulVec,matrix_eq]
  have eq : E.test F *ᵥ operator P Q Z u = 0 := by
    funext a
    rw [operator_eq]
    apply sum_eq_zero
    intro i _
    by_cases h : i.val ∈ F.val
    · obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp
        (Shortening.full_line (E.data F) (E.support F) i.val h P.v)
      change u ⬝ᵥ (E.data F).x = 0 at hu
      rw [show point d P.v i.val = _ from hb.symm,dotProduct_smul,hu,smul_zero,
        mul_zero,mul_zero,zero_mul]
    have zero := not_ne_iff.mp (mt (E.support F _).mpr h)
    rw [show gammaForm d i.val (E.test F) = 0 from zero,mul_zero]
  rw [(E.data F).test,Frame.outer_mulVec] at eq
  exact (smul_eq_zero.mp eq).resolve_right (E.data F).x_ne

lemma restricted {ι : Type*} {v : ι → Vec 3 K} (g : FrameMap.General v) (S : Finset ι) :
    FrameMap.General (fun i : S => v i.val) := by
  classical
  intro z nz I h
  have le := g z nz (I.image Subtype.val) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h j hj)
  rwa [card_image_of_injective _ Subtype.val_injective] at le

variable {P Q : Setup d s}
lemma Weak.few (H : Weak P Q) : (parts d 2).card ≤ 3 := by
  by_contra! high
  obtain ⟨E⟩ := FrameMap.atoms d
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show 4 ≤ (univ : Finset (Target d)).card by
    simpa [Target])
  have hc : Fintype.card ↥S = 4 := (Fintype.card_coe S).trans hS
  have nz (Z : ↥P.Z) (h : Z ≠ 0) : matrix (operator P Q Z) ≠ 0 := by
    obtain ⟨u,hu⟩ := escape P Q H.escapes H.transverse h
    exact fun he => hu (by rw [← matrix_eq,he,zero_mulVec])
  obtain ⟨c,_,eq⟩ := FrameMap.unique hc
    (restricted (FrameMap.rows E (Sections.two le_rfl _)) S)
    (restricted (FrameMap.columns E (Sections.two le_rfl _)) S)
    (fun i => relates P Q E H.Z i.val) (fun i => relates P Q E H.W i.val)
    (nz H.Z H.ind.first) (nz H.W H.ind.second)
  obtain ⟨t,_,ne⟩ := wide P Q H.escapes H.transverse H.ind H.onto
  apply ne
  exact Submodule.mem_span_singleton.mpr ⟨c,by
    rw [← matrix_eq,← smul_mulVec,← eq,matrix_eq]⟩

end
end MatrixAlgebras.R017773.AtomProjection
