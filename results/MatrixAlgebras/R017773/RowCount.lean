import MatrixAlgebras.R017773.PartialCut

/-! Each row support carries two independent relations, even before
separation is known, by ruling out proportional restricted matrices. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x a : Vec 3 K}

lemma no_repeat (hx : X ∈ parts d 1) (n : 4 ≤ (classLabels P x).card) (j : Fin 21)
    (prop : ∀ i ∈ classLabels P x, ∃ t : K, ∀ z, A.y ⬝ᵥ z = 0 →
      U d i *ᵥ z = t • (U d j *ᵥ z)) : False := by
  have hj : P.J.card = 18 := by
    rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple _ _ _ hx]
  let idB : EraseB d A.y ∅ := ⟨LinearMap.id,fun _ _ _ => rfl,fun _ i hi => (notMem_empty i hi).elim⟩
  have sub : classLabels P x ⊆ P.J := class_sub _
  have h := off_cost idB P (by simpa using sub) j prop
  rw [sdiff_empty,hj] at h
  obtain ⟨i,hi,⟨M⟩⟩ := pivotB d A.y_ne (G := P.J \ classLabels P x)
    (by rw [card_sdiff_of_subset sub,hj]; omega)
  obtain ⟨ip,ix⟩ := mem_sdiff.mp hi
  have sub' : classLabels P x ⊆ P.J \ {i} := by
    intro l hl
    exact mem_sdiff.mpr ⟨sub hl,fun he => ix ((mem_singleton.mp he) ▸ hl)⟩
  have k := off_cost M P sub' j prop
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr ip),hj,card_singleton] at k
  omega

private lemma alone {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (L : Submodule K M) (le : Module.finrank K L ≤ 1) : ∃ v : L, ∀ w : L, ∃ c : K, c • v = w :=
  finrank_le_one_iff.mp le

lemma unrestricted_cost (hs : IsSupport d B X) (hx : X ∈ parts d 1) (nz : P.rows x ≠ 0) :
    2 + Module.finrank K (classCode P x).range ≤ (classLabels P x).card := by
  have h := three_word x A P hs hx nz
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (classCode P x).range
  rw [show Module.finrank K (Space P x) = (classLabels P x).card by simp [Space]] at he
  let D := (classCode P x).range.dualAnnihilator
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  let k : classLabels P x := ⟨j.val,(class_iff _ j).mpr hj⟩
  have nb (i : classLabels P x) : beta d (vecMulVec x A.y) i.val ≠ 0 := by
    have hn := (class_iff x (⟨i,class_sub _ i.property⟩ : P.J)).mp i.property
    rw [P.row_apply] at hn
    exact hn
  let c (i : classLabels P x) := P.u ⬝ᵥ point d P.v i.val
  have nc (i) : c i ≠ 0 := P.generic _ (class_sub _ i.property)
  have ne : D ≠ ⊥ := by
    intro eq
    have h := relation_mem P x P.u (v0 P)
    rw [show (classCode P x).range.dualAnnihilator = ⊥ from eq,Submodule.mem_bot] at h
    apply mul_ne_zero (nc k) (nb k)
    exact (read_rel P x P.u (v0 P) k).symm.trans (by rw [h]; rfl)
  have dim : Module.finrank K (classCode P x).range.dualAnnihilator ≠ 0 :=
    fun he => ne (Submodule.finrank_eq_zero.mp he)
  by_contra! bad
  have one : Module.finrank K D ≤ 1 := by unfold D; omega
  obtain ⟨w,hw⟩ := alone D one
  apply no_repeat A P hx (x := x) (by omega) k.val
  intro l hl
  let i : classLabels P x := ⟨l,hl⟩
  refine ⟨c i / c k,fun z hz => ?_⟩
  funext a
  let u : Vec 3 K := Pi.single a 1
  let t : Source A.y := ⟨z,hz⟩
  obtain ⟨b,hb⟩ := hw ⟨_,relation_mem P x P.u (v0 P)⟩
  obtain ⟨q,hq⟩ := hw ⟨_,relation_mem P x u t⟩
  have eq (j : classLabels P x) :
      (U d j.val *ᵥ z) a * b = c j * q := by
    let y := (Pi.single j 1 : Space P x)
    have eb : b * w.val y = c j * beta d (vecMulVec x A.y) j.val :=
      (congrArg (fun f : D => f.val y) hb).trans (read_rel P x P.u (v0 P) j)
    have eq : q * w.val y = (U d j.val *ᵥ z) a * beta d (vecMulVec x A.y) j.val := by
      have e : q * w.val y = (u ⬝ᵥ point d t.val j.val) * beta d (vecMulVec x A.y) j.val :=
        (congrArg (fun f : D => f.val y) hq).trans (read_rel P x u t j)
      simpa [u,t,point] using e
    apply mul_right_cancel₀ (nb j)
    linear_combination q * eb - b * eq
  have bn : b ≠ 0 := by
    intro e
    rw [e,zero_smul] at hb
    exact mul_ne_zero (nc k) (nb k) ((read_rel P x P.u (v0 P) k).symm.trans
      ((congrArg (fun f : D => f.val (Pi.single k 1)) hb.symm)))
  change (U d i.val *ᵥ z) a = c i / c k * (U d k.val *ᵥ z) a
  apply mul_right_cancel₀ bn
  rw [eq, mul_assoc,eq,← mul_assoc,div_mul_cancel₀ _ (nc k)]

lemma at_least_five (hs : IsSupport d B X) (hx : X ∈ parts d 1) (nz : P.rows x ≠ 0) :
    5 ≤ (classLabels P x).card := by
  have := unrestricted_cost A P hs hx nz
  have := three_word x A P hs hx nz
  omega

end
end MatrixAlgebras.R017773.RayDimension

