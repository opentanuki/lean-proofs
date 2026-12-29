import MatrixAlgebras.R017773.FlagPencil
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.SecondRelation
lemma output_surj (D : Direction d v) (R : Relation d v)
    (cols : ∀ i e, (fun B : ↥(Z d v) => B.val.2 i • (W d i).col e) ∈ (A R).range)
    {B : ↥(Z d v)} (hn : B ≠ 0) : Function.Surjective (value R B) := by
  by_contra h
  rw [← LinearMap.range_eq_top] at h
  obtain ⟨w,hw⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
  obtain ⟨s,sw,zero⟩ := Exterior.separate hw.2
  have ns : s ≠ 0 := fun hz => sw (by rw [hz,zero_dotProduct])
  obtain ⟨I,sz,test⟩ := Sections.two le_rfl (cycle (cycle d)) s ns
  have off i (hi : i ∈ External.outside (cycle (cycle d)) s) : B.val.2 i = 0 := by
    by_contra ne
    obtain ⟨x,hx⟩ := (External.mem_outside _).mp hi
    apply hx
    rw [External.b,cycle_U,cycle_V,dotProduct_mulVec]
    have h : s ᵥ* W d i = 0 := by
      funext e
      have eq := zero _ (show B.val.2 i • (W d i).col e ∈ (value R B).range from
        ⟨⟨_,cols i e⟩,rfl⟩)
      rw [dotProduct_smul,smul_eq_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_left ne
    rw [h,zero_dotProduct]
  let forms := fun i => Placement.row (point d v i)
  obtain ⟨u,nu,hu⟩ : ∃ u : Vec 3 K, u ≠ 0 ∧ ∀ i ∈ I, forms i u = 0 := by
    by_contra! bad
    have det (u) (hz : ∀ i ∈ I, forms i u = 0) : u = 0 := by
      by_contra ne
      obtain ⟨i,hi,h⟩ := bad u ne
      exact h (hz i hi)
    obtain ⟨J,sub,card,_⟩ := exists_eval_basis_in I forms det
    have := card_le_card sub
    simp [Vec] at card
    omega
  apply hn
  apply second_zero d v D.cov D.nz nu
  have eval (i) : gamma (cycle (cycle d)) i (second_product d v u B).val =
      B.val.2 i * (u ⬝ᵥ point d v i) := by
    rw [gamma,cycle_W,cycle_U]
    exact second_eval d v u i B
  have eq := test (second_product d v u B).val
    (fun i hi => by rw [eval,off _ hi,zero_mul])
    (fun i hi => by rw [eval,dotProduct_comm,show point d v i ⬝ᵥ u = 0 from hu i hi,mul_zero])
  intro i
  rw [← eval,eq]
  simp [gamma]

end
end MatrixAlgebras.R017773.Flags
