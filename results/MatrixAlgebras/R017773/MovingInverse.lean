import MatrixAlgebras.R017773.MovingGeneric
import MatrixAlgebras.R017773.MovingFixed
import MatrixAlgebras.R017773.TwoCommuting
namespace MatrixAlgebras.R017773.Moving
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Col} {i j : Idx}

variable (F : CubicCode.Pair d v)
    (le : Module.finrank ℂ (residual d v) ≤ 1)
    (inv : ∀ i ∈ F.moving, Function.Injective (U d i).mulVecLin)
    (good : Good d v)

include inv in
lemma undo (hi : i ∈ F.moving) (z : Col) : point d ((U d i)⁻¹ *ᵥ z) i = z := by
  have e := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp (inv i hi))
  rw [point,mulVec_mulVec,mul_nonsing_inv _ e,one_mulVec]

include le inv in
lemma transport (hi : i ∈ F.moving) (hj : j ∈ F.moving) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w z, F.dir (F.param j) w ⬝ᵥ z =
      c * (F.dir (F.param i) w ⬝ᵥ point d ((U d j)⁻¹ *ᵥ z) i) := by
  obtain ⟨c,nc,hc⟩ := F.related le hi hj
  refine ⟨c,nc,fun w z => ?_⟩
  exact (congrArg (fun x => F.dir (F.param j) w ⬝ᵥ x) (undo F inv hj z)).symm.trans (hc _ _)

lemma interpolation (u t s : ℂ) (nt : t ≠ u) :
    ∃ a b : ℂ, ∀ w z, F.dir s w ⬝ᵥ z =
      a * (F.dir u w ⬝ᵥ z) + b * (F.dir t w ⬝ᵥ z) := by
  refine ⟨(t-s)/(t-u),(s-u)/(t-u),fun w z => ?_⟩
  change (w.val.1 - s • w.val.2) ⬝ᵥ z =
    _ * ((w.val.1 - u • w.val.2) ⬝ᵥ z) + _ * ((w.val.1 - t • w.val.2) ⬝ᵥ z)
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  have : t - u ≠ 0 := sub_ne_zero.mpr nt
  field_simp
  ring

include le inv good in
theorem pencil (ne : F.moving.Nonempty) :
    ∃ i ∈ F.moving, ∃ j ∈ F.moving, ∀ l ∈ F.moving, ∃ a b : ℂ, (U d l)⁻¹ =
      a • (U d i)⁻¹ + b • (U d j)⁻¹ := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj,diff⟩ := F.another hi
  obtain ⟨c,_,hc⟩ := transport F le inv hi hj
  refine ⟨i,hi,j,hj,fun l hl => ?_⟩
  obtain ⟨r,nr,hr⟩ := transport F le inv hi hl
  obtain ⟨a,b,h⟩ := interpolation F _ _ (F.param l) diff
  let q : Col := ![a,b*c,-r]
  have vanish : family d i j l q = 0 := by
    by_contra nz
    apply good.clean i j l (inv i hi) q
    refine ⟨nz,fun z => ?_⟩
    have e : point d (family d i j l q *ᵥ z) i ∈ ℂ ∙ point d v i := by
      apply (F.line_iff i ((F.mem_moving _).mp hi).1 _).mpr
      intro w
      have rw₁ := h w z
      rw [hr,hc] at rw₁
      change F.dir (F.param i) w ⬝ᵥ point d
        ((a • (U d i)⁻¹ + (b*c) • (U d j)⁻¹ + (-r) • (U d l)⁻¹) *ᵥ z) i = 0
      simp only [add_mulVec,smul_mulVec,point,mulVec_add,mulVec_smul,dotProduct_add,
        dotProduct_smul,smul_eq_mul]
      have undo₁ : U d i *ᵥ ((U d i)⁻¹ *ᵥ z) = z := undo F inv hi z
      rw [undo₁]
      unfold point at rw₁
      linear_combination -rw₁
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp e
    exact Submodule.mem_span_singleton.mpr ⟨t,inv i hi ((mulVec_smul _ _ _).trans ht)⟩
  change a • (U d i)⁻¹ + (b*c) • (U d j)⁻¹ + (-r) • (U d l)⁻¹ = 0 at vanish
  rw [neg_smul,← sub_eq_add_neg,sub_eq_zero] at vanish
  refine ⟨r⁻¹*a,r⁻¹*(b*c),?_⟩
  rw [mul_smul,mul_smul,← smul_add,vanish,inv_smul_smul₀ nr]


end
end MatrixAlgebras.R017773.Moving

