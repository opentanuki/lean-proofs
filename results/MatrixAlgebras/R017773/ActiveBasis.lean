import MatrixAlgebras.R017773.ActiveGeneric

/-! The four fixed directions form a basis of probes on the test
space. If each row space has dimension one, its normalized test
values are determined by the constant data alone. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

open MatrixAlgebras.R017773.External

variable {i j : Label}

lemma canonical_ratio (hi : i ∈ F.still)
    {s : Column} (hs : s ∈ RowSpace d (F.cluster i) F.moving (vector d F.moving)) (ns : s ≠ 0)
    (small : Module.finrank ℂ (RowSpace d (F.cluster i) F.moving (vector d F.moving)) ≤ 1)
    (j : Label) :
    ratio d (F.cluster i) F.moving i j =
      gamma d j (vecMulVec (point d v i) s) / gamma d i (vecMulVec (point d v i) s) := by
  have np := F.R.nonzero i
  have inU : point d v i ∈ (U d i).mulVecLin.range := ⟨v,rfl⟩
  obtain ⟨⟨u,hu⟩,nz⟩ := picked inU np
  have fx := ((F.mem_still i).mp hi).2
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (fx u)
  have he : a • point d v i = pick (U d i).mulVecLin.range := ha.trans hu
  have na : a ≠ 0 := fun e => nz (he.symm.trans (by rw [e,zero_smul]))
  obtain ⟨t,nt⟩ := picked hs ns
  have eq : ℂ ∙ s = RowSpace d (F.cluster i) F.moving (vector d F.moving) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs))
      (by rw [finrank_span_singleton ns]; exact small)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ t)
  rw [eq] at hb
  have nb : b ≠ 0 := fun e => nt (hb.symm.trans (by rw [e,zero_smul]))
  unfold ratio canonical
  rw [← he,← hb,smul_vecMulVec,vecMulVec_smul]
  change gammaForm d j (a • b • _) / gammaForm d i (a • b • _) = _
  rw [map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ na,mul_div_mul_left _ _ nb]
  rfl

lemma representatives (four : (F.still.image F.param).card = 4) :
    ∃ S ⊆ F.still, S.card = 4 ∧ Set.InjOn F.param ↑S := by
  classical
  let I := F.still.image F.param
  have pick (t : ↥I) : ∃ i ∈ F.still, F.param i = t.val := mem_image.mp t.property
  choose g hg he using pick
  let S := univ.image g
  have ge : Function.Injective g := by
    intro i j eq
    exact Subtype.ext ((he i).symm.trans (by rw [eq,he]))
  have sub : S ⊆ F.still := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact hg t
  have sz : S.card = 4 := by rw [show S = univ.image g from rfl,card_image_of_injective _ ge,
    card_univ,Fintype.card_coe,four]
  refine ⟨S,sub,sz,?_⟩
  intro x hx y hy eq
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  exact congrArg g (Subtype.ext ((he a).symm.trans (eq.trans (he b))))

def Normalized (i : Label) (T : Mat ℂ) : Prop :=
  T ∈ E d v ∧ gamma d i T = 1 ∧
    (∀ j ∈ F.still, gamma d j T ≠ 0 → F.param i = F.param j) ∧
    (∀ j ∈ F.moving, gamma d j T ≠ 0) ∧
    ∀ j, gamma d j T = ratio d (F.cluster i) F.moving i j

lemma normalize (hi : i ∈ F.still) {r u}
    (active : ∀ j ∈ F.still, gamma d j (F.interpTest r u) ≠ 0 ↔ F.param i = F.param j)
    (all : ∀ j ∈ F.moving, gamma d j (F.interpTest r u) ≠ 0)
    {s : Column} (hs : s ∈ RowSpace d (F.cluster i) F.moving (vector d F.moving))
    (ns : s ≠ 0) (eq : F.interpTest r u = vecMulVec (point d v i) s)
    (small : Module.finrank ℂ (RowSpace d (F.cluster i) F.moving (vector d F.moving)) ≤ 1) :
    ∃ T, F.Normalized i T := by
  let T := F.interpTest r u
  let c := gamma d i T
  have nc : c ≠ 0 := (active i hi).mpr rfl
  have value (j) : gamma d j (c⁻¹ • T) = gamma d j T / c := by
    change gammaForm d j (c⁻¹ • T) = _
    rw [map_smul,smul_eq_mul,div_eq_inv_mul]
    rfl
  refine ⟨c⁻¹ • T,Submodule.smul_mem _ _ (F.interp_mem r u),?_,?_,?_,?_⟩
  · rw [value]
    exact div_self nc
  · intro j hj ne
    apply (active j hj).mp
    rw [value] at ne
    exact fun e => ne (by rw [show gamma d j T = 0 from e,zero_div])
  · intro j hj
    rw [value]
    exact div_ne_zero (all j hj) nc
  intro j
  rw [value,F.canonical_ratio hi hs ns small,← eq]

end Pair

end
end MatrixAlgebras.R017773.CubicCode

