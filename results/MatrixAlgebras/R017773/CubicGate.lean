import MatrixAlgebras.R017773.CubicPivots

/-! Bounding the number of pivots when the lift does not grow.
Each pivot at a nonzero parameter either costs an extra label or
has second matrix supported on one fixed row line. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

namespace Pair
variable (F : Pair d v)

open MatrixAlgebras.R017773.TwoImage

namespace Pivots
variable {F} (P : F.Pivots)

variable (s : Vec 3 K) (ns : s ≠ 0)
variable (h : ∀ u, ∃ x, combine (C:=F.B) u = vecMulVec x s)
variable (eq : Module.finrank K (secondSpan d v F.G) ≤ Module.finrank K (lifted d v))

def single (F : Pair d v) (i : Fin 21) : Prop := ∃ w : ↥(code F), w.val i = 1 ∧ ∀ j, j ≠ i → w.val j = 0

include h P in
lemma isolated {i} (hi : i ∈ P.I) (ni : F.param i ≠ 0) (one : single (F := F) i)
    (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) : V d i *ᵥ z = 0 := by
  obtain ⟨w,hw,out⟩ := one
  funext a
  let T := vecMulVec z (Pi.single a 1 : Vec 3 K)
  have ht : T ∈ (along s).ker := by
    change s ᵥ* T = 0
    unfold T
    rw [vecMul_vecMulVec,hz,zero_smul]
  let U := (⟨T,ht⟩ : ↥(along s).ker)
  have he := gate_orthogonal F s h (TwoImage.sub F) (Subset.refl _)
    (show gate F s F.G U ∈ (gate F s F.G).range from ⟨U,rfl⟩)
  have e := (Submodule.mem_dualAnnihilator _).mp he
    _ (show compress F F.G w ∈ (compress F F.G).range from ⟨w,rfl⟩)
  change (∑ k : F.G, F.t k.val * F.param k.val *
    beta d T k.val * w.val k.val) = 0 at e
  rw [sum_eq_single (⟨i,P.sub hi⟩ : ↥F.G) (by
    intro j _ ne
    rw [out _ (fun e => ne (Subtype.ext e)),mul_zero])
    (fun n => (n (mem_univ _)).elim)] at e
  change F.t i * F.param i * beta d T i * w.val i = 0 at e
  rw [hw,mul_one] at e
  have van := (mul_eq_zero.mp e).resolve_left (mul_ne_zero ((F.mem i).mp (P.sub hi)) ni)
  unfold T at van
  rw [Frame.eval_row,← dotProduct_mulVec,single_one_dotProduct] at van
  exact van

include eq in
lemma partner {i} (hi : i ∈ P.I) (nsingle : ¬ single F i) :
    ∃ j ∈ F.G \ P.I, F.param j = F.param i := by
  obtain ⟨w,hw,z,same⟩ := P.concentrated eq i hi
  by_contra! no
  apply nsingle
  refine ⟨w,hw,fun j hj => ?_⟩
  by_cases h : j ∈ P.I
  · exact z j h hj
  by_cases mem : j ∈ F.G
  · exact by_contra (fun ne => no j (mem_sdiff.mpr ⟨mem,h⟩) (same j ne))
  exact outside F w j mem

variable [CharZero K] (none : noAtom d)
include none in
lemma zero_count (I : Support 21) (subI : I ⊆ P.I) (zero : ∀ i ∈ I, F.param i = 0) :
    I.card ≤ 2 := by
  by_contra! big
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < I.card by omega)
  have le := P.two none (subI hi) (subI hj) ne ((zero j hj).trans (zero i hi).symm)
    I (subI.trans P.sub) (fun k hk => (zero k hk).trans (zero i hi).symm)
  omega

include none in
lemma unique {i j k} (hi : i ∈ P.I) (hj : j ∈ P.I) (hk : k ∈ F.G \ P.I)
    (same : F.param k = F.param i) (other : F.param k = F.param j) : i = j := by
  by_contra ne
  have sub' : ({k,i,j} : Support 21) ⊆ F.G := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨(mem_sdiff.mp hk).1,P.sub hi,P.sub hj⟩
  have eq := other.symm.trans same
  have le := P.two none hi hj ne eq _ sub' (by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact same
    · rfl
    · exact eq)
  have ki : k ≠ i := fun e => (mem_sdiff.mp hk).2 (e ▸ hi)
  have kj : k ≠ j := fun e => (mem_sdiff.mp hk).2 (e ▸ hj)
  simp [ki,kj,ne] at le

include P eq none ns h in
theorem count : 2 * Module.finrank K (code F) ≤ F.G.card + 5 := by
  classical
  let Z := P.I.filter (fun i => F.param i = 0)
  let S := P.I.filter (fun i => F.param i ≠ 0 ∧ single F i)
  let J := P.I \ (S ∪ Z)
  have z : Z.card ≤ 2 := P.zero_count none Z (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have le := Line.rows (cycle d) le_rfl ns S (by
    intro i hi
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hi
    rw [cycle_U]
    exact P.isolated s h h₀ h₁ h₂)
  have partner (i : ↥J) : ∃ k : ↥(F.G \ P.I), F.param k.val = F.param i.val := by
    obtain ⟨hi,no⟩ := mem_sdiff.mp i.property
    have n : F.param i.val ≠ 0 := fun e => no (mem_union_right _ (mem_filter.mpr ⟨hi,e⟩))
    obtain ⟨k,hk,he⟩ := P.partner eq hi
      (fun h => no (mem_union_left _ (mem_filter.mpr ⟨hi,n,h⟩)))
    exact ⟨⟨k,hk⟩,he⟩
  choose f hf using partner
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (P.unique none (mem_sdiff.mp i.property).1 (mem_sdiff.mp j.property).1
      (f i).property (hf i) (e.symm ▸ hf j))
  have l := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset P.sub] at l
  have t : P.I.card ≤ J.card + (S ∪ Z).card := by
    have sub' : S ∪ Z ⊆ P.I := union_subset (filter_subset _ _) (filter_subset _ _)
    unfold J
    rw [card_sdiff_of_subset sub']
    omega
  have := card_union_le S Z
  have := card_le_card P.sub
  rw [← P.size]
  omega

end Pivots

end Pair

end
end MatrixAlgebras.R017773.CubicCode

