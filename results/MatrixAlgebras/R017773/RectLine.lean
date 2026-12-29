import MatrixAlgebras.R017773.RectSub

/-! Four-label capacity for any separated projected row code from
the rectangular lower bound of eleven. -/
namespace MatrixAlgebras.R017773.RectCut
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.External
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s a : Vec 3 K}
variable {I : Support 21}
variable (P : Setup d s)

lemma four (eleven : Eleven K) (hp : Separated P) (hj : P.J.card = 18)
    (hy : Module.finrank K P.Y = 2)
    (ha : a ≠ 0) (sub : I ⊆ P.J) (gone : ∀ i ∈ I, Gone d s a i) :
    I.card ≤ 4 := by
  by_contra! many
  obtain ⟨G,sub',sz⟩ := exists_subset_card_eq (show 5 ≤ I.card from many)
  obtain ⟨T,ht,ht',e,he⟩ := choose_rows P hp ha (I := G) (fun i hi => gone i (sub' hi))
  rw [hy] at ht'
  obtain ⟨M⟩ := erase_rows P (ht.trans sdiff_subset) e he
  let O := (P.J \ G) \ T
  have ho : O.card = 11 := by
    unfold O
    rw [card_sdiff_of_subset ht,
      card_sdiff_of_subset (sub'.trans sub),hj,sz,ht']
  obtain ⟨i,hi,z,hz⟩ := exists_pivot d ha (O := O) (by omega)
  obtain ⟨N⟩ := erase_one hz
  have le := lower_bound (L := O.erase i) M N eleven (by
    intro j h
    by_cases eq : j = i
    · exact Or.inr (Or.inr (mem_singleton.mpr eq))
    by_cases jt : j ∈ T
    · exact Or.inr (Or.inl jt)
    left
    by_cases jg : j ∈ G
    · exact gone _ (sub' jg)
    have jn : j ∉ P.J := fun hj => h
      (mem_erase.mpr ⟨eq,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,jg⟩,jt⟩⟩)
    intro w hw
    change TwoConductors.point d w j ∈ _
    rw [P.zero j jn w hw]
    exact Submodule.zero_mem _)
  have := card_erase_add_one hi
  omega

variable [Infinite K] {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P : Setup d A.y)

lemma row_rank (hx : X ∈ parts d 1) (hs : IsSupport d B X) :
    Module.finrank K P.Y = 2 := by
  have hj := complement A P hx
  have hy := ysmall A P hs hj
  have le := P.cost
  rw [show P.Jᶜ.card = 3 by rw [hj,compl_compl,parts_triple d 1 _ hx]] at le
  have he := P.rows.finrank_range_add_finrank_ker
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at he
  unfold Setup.Y at hy ⊢
  omega

theorem capacity (eleven : Eleven K) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Separated P) : Shortening.ProjectedCapacity A := by
  intro a ha I sub gone
  have hj := complement A P hx
  apply four P eleven hp _ (row_rank A P hx hs) ha _ gone
  · rw [hj,card_compl,Fintype.card_fin,parts_triple d 1 _ hx]
  · rwa [hj]

end
end MatrixAlgebras.R017773.RectCut
