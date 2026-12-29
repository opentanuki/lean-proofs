import MatrixAlgebras.R017773.TwoImage
import MatrixAlgebras.R017773.CubicChain

/-! In the common-row case the three-dimensional image covers the
entire row line. The labels complementary to its support are in a
column plane. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.CubicCode MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Placement
noncomputable section
variable {K : Type*} [NontriviallyNormedField K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}
variable (F : Pair d v) (s : Vec 3 K) (ns : s ≠ 0)
variable (h : ∀ u, ∃ x, combine (C:=F.B) u = vecMulVec x s)

abbrev core := support d F.B
abbrev lost := F.G \ core F
abbrev holes := (core F)ᶜ
abbrev space := Internal.tests (cycle (cycle d)) (holes F)
abbrev delta := Module.finrank K (space F)

lemma sub : core F ⊆ F.G := F.all _ F.hb

lemma eval (u : Vec 3 K) (i : Fin 21) :
    gamma d i (combine (C:=F.B) u) = F.t i * F.param i * (u ⬝ᵥ point d v i) := by
  change gammaForm d i (∑ a, u a • F.B a) = _
  rw [map_sum,dotProduct,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,show gammaForm d i (F.B j) = _ from F.bv i j]
  ring

include ns h in
lemma row_space [IsAlgClosed K] (x : Vec 3 K) : ∃ u, combine (C:=F.B) u = vecMulVec x s := by
  obtain ⟨e,he⟩ := Joint.normalize ns
  rw [dotProduct_comm] at he
  let M := (evaluate e).comp (combine (C:=F.B))
  have value (u) : combine (C:=F.B) u = vecMulVec (M u) s := by
    obtain ⟨w,hw⟩ := h u
    change _ = vecMulVec (combine (C:=F.B) u *ᵥ e) s
    rw [hw,Frame.outer_mulVec,he,one_smul]
  have inj : Function.Injective M := by
    intro a b e
    apply F.inject F.hb F.nb
    rw [value a,value b,e]
  obtain ⟨u,rfl⟩ := LinearMap.injective_iff_surjective.mp inj x
  exact ⟨u,value u⟩

include ns h in
lemma zero_columns [IsAlgClosed K] : holes F ⊆ Frame.labels (cycle (cycle d)) s := by
  intro i hi
  apply Frame.mem_labels.mpr
  intro z
  obtain ⟨u,e⟩ := row_space F s ns h z
  rw [cycle_U,cycle_V]
  have e' : gamma d i (vecMulVec z s) = s ⬝ᵥ (W d i *ᵥ z) := by
    simp only [gamma,vecMulVec_apply,dotProduct,mulVec,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [← e',← e,eval]
  have nz : F.t i * F.param i = 0 := by
    by_contra hn
    exact mem_compl.mp hi ((F.mem_second _).mpr
      ⟨(F.mem _).mpr (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn⟩)
  rw [nz,zero_mul]

include ns h in
lemma delta_two [IsAlgClosed K] : delta F ≤ 2 := by
  have sub := zero_columns F s ns h
  exact Internal.small_dim ((card_le_card sub).trans (Sections.eight le_rfl _ _ ns)) sub ns

lemma supp (T : space F) (i : Fin 21) (hi : i ∈ core F) : beta d T.val i = 0 := by
  have f := T.property
  exact f i (notMem_compl.mpr hi)


lemma no_small (none : ¬ (parts d 1).Nonempty) {I : Support 21} (n : I.card ≤ 3)
    (T : Mat K) (kill : ∀ i ∉ I, beta d T i = 0) : T = 0 := by
  classical
  by_contra nt
  let S := univ.filter fun i => beta d T i ≠ 0
  have hs : IsSupport d T S := fun i => by simp [S]
  have l := slice_weight d T S hs nt
  have sub : S ⊆ I := fun i hi => by_contra fun h => (hs _).mp hi (kill i h)
  exact none ⟨S,(mem_parts d 1 _).mpr ⟨le_antisymm ((card_le_card sub).trans n) l,T,hs⟩⟩

lemma delta_zero (none : ¬ (parts d 1).Nonempty) (n : (holes F).card ≤ 3) : delta F = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro T hT
  rw [Submodule.mem_bot]
  exact no_small none n T hT

lemma delta_one (none : ¬ (parts d 1).Nonempty) (n : (holes F).card ≤ 4) : delta F ≤ 1 := by
  by_cases low : (holes F).card ≤ 3
  · rw [delta_zero F none low]; decide
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (holes F).card by omega)
  let f := (betaForm d i).comp (space F).subtype
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro T hT
    apply Subtype.ext
    apply no_small none (I := (holes F).erase i) (by rw [card_erase_of_mem hi];omega)
    intro j hj
    by_cases he : j = i
    · subst j; exact hT
    exact T.property j fun h => hj (mem_erase.mpr ⟨he,h⟩)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (Module.finrank_self K)

end
end MatrixAlgebras.R017773.TwoImage
