import MatrixAlgebras.R017773.TwoRelations

/-! Dimension at most fourteen for the degree-two products in the
common-row case. A large exceptional group loses two coordinates,
while a small one forces a sharper estimate on the test space. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.CubicCode MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Placement
noncomputable section
variable {K : Type*} [NontriviallyNormedField K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}
variable (F : Pair d v) (s : Vec 3 K) (ns : s ≠ 0)
variable (h : ∀ u, ∃ x, combine (C:=F.B) u = vecMulVec x s)

lemma outside (w : code F) (i) (hi : i ∉ F.G) : w.val i = 0 := by
  have sub : code F ≤ (LinearMap.proj i).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,z,rfl⟩
    exact ite_eq_right hi
  exact sub w.property

lemma proportional (w : code F) {i j : Fin 21} (hi : i ∈ F.G) (hj : j ∈ F.G)
    {c : K} (eq : c • U d i = U d j) : w.val j = c ^ 2 * w.val i := by
  let f (k : Fin 21) : (Fin 21 → K) →ₗ[K] K := LinearMap.proj k
  have sub : code F ≤ (f j - (c ^ 2) • f i).ker := by
    unfold f
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,z,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply,
      LinearMap.proj_apply,LinearMap.proj_apply,ite_eq_left hi,ite_eq_left hj]
    unfold point
    rw [← eq,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub w.property))

lemma plain : Function.Injective (compress F F.G) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ F.G
  · exact congrFun hw ⟨i,hi⟩
  exact outside F w i hi

variable [IsAlgClosed K]
include h in
lemma test_count : Module.finrank K (secondSpan d v F.G) + 6 ≤ F.G.card + delta F :=
  test_estimate F s h (sub F) (Subset.refl _) (plain F)

include ns h in
lemma count : Module.finrank K (secondSpan d v F.G) + 4 ≤ F.G.card := by
  have := test_count F s h
  have := delta_two F s ns h
  omega

def Repeats : Prop :=
  ∀ i ∈ F.G, ∀ L ⊆ F.G, 3 ≤ L.card → (∀ j ∈ L, F.param j = F.param i) →
    ∀ j ∈ L, U d j ∈ K ∙ U d i

include h in
lemma save_two (prop : Repeats F) (many : 3 ≤ (lost F).card) :
    Module.finrank K (secondSpan d v F.G) + 8 ≤ F.G.card + delta F := by
  obtain ⟨J,subJ,nJ⟩ := exists_subset_card_eq (show 2 ≤ (lost F).card by omega)
  have sub' : lost F ⊆ F.G := sdiff_subset
  have subG := subJ.trans sub'
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (lost F \ J).card by
    rw [card_sdiff_of_subset subJ,nJ]; omega)
  obtain ⟨hi,out⟩ := mem_sdiff.mp hi
  have zero (j) (hj : j ∈ lost F) : F.param j = 0 :=
    by_contra fun nz => (mem_sdiff.mp hj).2 ((F.mem_second _).mpr ⟨sub' hj,nz⟩)
  have rep := prop i (sub' hi) _ sub' many fun j hj => (zero _ hj).trans (zero _ hi).symm
  have keep : core F ⊆ F.G \ J := fun j hj => mem_sdiff.mpr
    ⟨sub F hj,fun e => (mem_sdiff.mp (subJ e)).2 hj⟩
  have inj : Function.Injective (compress F (F.G \ J)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    have read (j) (hj : j ∈ F.G) (out : j ∉ J) : w.val j = 0 :=
      congrFun hw ⟨j,mem_sdiff.mpr ⟨hj,out⟩⟩
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ F.G
    · by_cases hit : j ∈ J
      · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (rep _ (subJ hit))
        rw [proportional F w (sub' hi) hj hc,read _ (sub' hi) out,mul_zero]
        rfl
      exact read _ hj hit
    exact outside F w j hj
  have estimate := test_estimate F s h keep sdiff_subset inj
  have bound := card_le_card subG
  rw [card_sdiff_of_subset subG] at estimate
  unfold code at estimate
  omega


include ns h in
theorem fourteen (n : F.G.card ≤ 20) (none : ¬ (parts d 1).Nonempty) (prop : Repeats F) :
    Module.finrank K (secondSpan d v F.G) ≤ 14 := by
  have le := test_count F s h
  have max := delta_two F s ns h
  by_cases many : 3 ≤ (lost F).card
  · have := save_two F s h prop many
    omega
  rw [lost,card_sdiff_of_subset (sub F)] at many
  by_cases small : F.G.card ≤ 18
  · omega
  by_cases big : F.G.card = 20
  · have := delta_zero F none (by rw [holes,card_compl,Fintype.card_fin];omega)
    omega
  have := delta_one F none (by rw [holes,card_compl,Fintype.card_fin];omega)
  omega

end
end MatrixAlgebras.R017773.TwoImage
