import MatrixAlgebras.R017773.CubicAnother
import MatrixAlgebras.R017773.FlagFinish

/-! An invertible moving pair gives a common operator on the output
space. Each still image is an eigenline, with eigenvalue an injective
fractional linear function of its parameter. -/
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}
variable (F : Pair d v)
variable {i j l : Fin 21}

private lemma undo (A : Mat ℂ) (inj : Function.Injective A.mulVecLin) (p : Vec 3 ℂ) :
    A *ᵥ (A⁻¹ *ᵥ p) = p := by
  have u := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  rw [mulVec_mulVec,mul_nonsing_inv A u,one_mulVec]

private lemma column (hl : l ∈ F.still) :
    ∃ a : Fin 3, point d v l ∈ ℂ ∙ (U d l).col a := by
  obtain ⟨a,ha⟩ : ∃ a, (U d l).col a ≠ 0 := by
    by_contra! h
    have hz : U d l = 0 := Matrix.ext fun b a => congrFun (h a) b
    apply F.R.nonzero l
    rw [point,hz,zero_mulVec]
  have mem := ((F.mem_still l).mp hl).2 (Pi.single a 1)
  change U d l *ᵥ Pi.single a 1 ∈ ℂ ∙ point d v l at mem
  rw [mulVec_single_one] at mem
  exact ⟨a,Extras.reverse_line ha mem⟩

private lemma eval_dir (hl : l ∈ F.G) (s : ℂ) (w : ↥F.relations) :
    F.dir s w ⬝ᵥ point d v l = (F.param l - s) * (w.val.2 ⬝ᵥ point d v l) := by
  change (w.val.1 - s • w.val.2) ⬝ᵥ point d v l = _
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,F.relation_value w l hl,sub_mul]

variable (le : Module.finrank ℂ (residual d v) ≤ 1)
variable (inv : ∀ i ∈ F.moving, Function.Injective (U d i).mulVecLin)
variable (outside : ∀ i j l : Fin 21, ∀ a : Fin 3,
  v ∉ (ℂ ∙ ((U d i)⁻¹ *ᵥ (U d l).col a)) ⊔ (ℂ ∙ ((U d j)⁻¹ *ᵥ (U d l).col a)))

include inv outside in
private lemma eigen_eq (hi : i ∈ F.moving) (hj : j ∈ F.moving) (hl : l ∈ F.still)
    (c : ℂ) (rel : ∀ w z, F.dir (F.param j) w ⬝ᵥ point d z j =
        c * (F.dir (F.param i) w ⬝ᵥ point d z i)) :
    (F.param l - F.param j) • ((U d j * (U d i)⁻¹) *ᵥ point d v l) =
      (c * (F.param l - F.param i)) • point d v l := by
  let x := (U d i)⁻¹ *ᵥ point d v l
  let z := (U d j)⁻¹ *ᵥ point d v l
  let a := F.param l - F.param j
  let b := c * (F.param l - F.param i)
  have ex : point d x i = point d v l := undo _ (inv i hi) _
  have ez : point d z j = point d v l := undo _ (inv j hj) _
  have line : point d (a • x - b • z) i ∈ ℂ ∙ point d v i := by
    apply (F.line_iff _ ((F.mem_moving _).mp hi).1 _).mpr
    intro w
    have h := rel w z
    have gl := ((F.mem_still l).mp hl).1
    rw [ez,F.eval_dir gl] at h
    have eq : point d (a • x - b • z) i = a • point d x i - b • point d z i := by
      rw [point,mulVec_sub,mulVec_smul,mulVec_smul]; rfl
    rw [eq,ex,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      F.eval_dir gl]
    unfold a b
    linear_combination (F.param l - F.param i) * h
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp line
  have e : t • v = a • x - b • z := (inv i hi) (by
    rw [mulVecLin_apply,mulVec_smul]; exact ht)
  have t0 : t = 0 := by
    by_contra nz
    obtain ⟨k,hk⟩ := F.column hl
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hk
    apply outside i j l k
    have m : t • v ∈ (ℂ ∙ ((U d i)⁻¹ *ᵥ (U d l).col k)) ⊔
        (ℂ ∙ ((U d j)⁻¹ *ᵥ (U d l).col k)) := by
      rw [e,sub_eq_add_neg]
      refine Submodule.mem_sup.mpr ⟨_,?_,_,?_,rfl⟩
      · apply Submodule.smul_mem
        exact Submodule.mem_span_singleton.mpr ⟨s,by rw [← mulVec_smul,hs]⟩
      · apply Submodule.neg_mem
        apply Submodule.smul_mem
        exact Submodule.mem_span_singleton.mpr ⟨s,by rw [← mulVec_smul,hs]⟩
    simpa [inv_smul_smul₀ nz] using Submodule.smul_mem _ t⁻¹ m
  rw [t0,zero_smul,eq_comm,sub_eq_zero] at e
  have h := congrArg (U d j).mulVecLin e
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_smul,mulVec_smul] at h
  rw [← mulVec_mulVec]
  change a • (U d j *ᵥ x) = b • point d v l
  exact h.trans (congrArg (b • ·) ez)

private lemma fraction {s t c x y : ℂ} (st : s ≠ t) (nc : c ≠ 0)
    (xs : x - s ≠ 0) (ys : y - s ≠ 0)
    (eq : c * (x - t) / (x - s) = c * (y - t) / (y - s)) : x = y := by
  have h := (div_eq_div_iff xs ys).mp eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show c * (s - t) * (x - y) = 0 from ?_)).resolve_left
    (mul_ne_zero nc (sub_ne_zero.mpr st))
  linear_combination -h

include le inv outside in
lemma still_parameters (ne : F.moving.Nonempty) :
    (F.still.image F.param).card ≤ 3 := by
  classical
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj,diff⟩ := F.another hi
  obtain ⟨c,nc,rel⟩ := F.related le hi hj
  let I := F.still.image F.param
  choose k hk param using fun x : ↥I => mem_image.mp x.property
  let T : Module.End ℂ (Vec 3 ℂ) := (U d j * (U d i)⁻¹).mulVecLin
  let p (x : ↥I) := point d v (k x)
  have eval (x : ↥I) : (x.val - F.param j) • T (p x) =
      (c * (x.val - F.param i)) • p x := by
    have h := F.eigen_eq inv outside hi hj (hk x) c rel
    rw [param x] at h
    exact h
  have nz (x : ↥I) : x.val - F.param j ≠ 0 := by
    intro eq
    have h := eval x
    rw [eq,zero_smul,sub_eq_zero.mp eq] at h
    exact smul_ne_zero (mul_ne_zero nc (sub_ne_zero.mpr diff))
      (F.R.nonzero (k x)) h.symm
  let μ (x : ↥I) := c * (x.val - F.param i) / (x.val - F.param j)
  have inj : Function.Injective μ := fun x y e =>
    Subtype.ext (fraction diff nc (nz x) (nz y) e)
  have eigen (x : ↥I) : T.HasEigenvector (μ x) (p x) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,F.R.nonzero _⟩
    unfold μ
    rw [div_eq_inv_mul,mul_smul,← eval x,inv_smul_smul₀ (nz x)]
  have h := (T.eigenvectors_linearIndependent' μ inj p eigen).fintype_card_le_finrank
  rw [Fintype.card_coe,show Module.finrank ℂ (Vec 3 ℂ) = 3 by simp [Vec]] at h
  exact h

include le inv outside in
theorem still_six (ne : F.moving.Nonempty) : F.still.card ≤ 6 := by
  classical
  let I := F.still.image F.param
  have small : I.card ≤ 3 := F.still_parameters le inv outside ne
  let fiber (t : ℂ) := F.still.filter (fun i => F.param i = t)
  have size (t) (ht : t ∈ I) : (fiber t).card ≤ 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    apply (Narrow.every d).2.1 _ (F.R.nonzero i)
    intro j hj z
    obtain ⟨h,he⟩ := mem_filter.mp hj
    obtain ⟨gj,fix⟩ := (F.mem_still j).mp h
    exact Submodule.mem_span_singleton_trans (fix z)
      ((F.parameter_iff ((F.mem_still i).mp hi).1 gj).mp he.symm)
  have cover : F.still ⊆ I.biUnion fiber := fun i hi => mem_biUnion.mpr
    ⟨F.param i,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum size))
  rw [sum_const,smul_eq_mul] at h
  omega

end
end MatrixAlgebras.R017773.CubicCode.Pair
