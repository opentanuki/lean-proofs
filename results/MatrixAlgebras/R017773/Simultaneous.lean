import MatrixAlgebras.R017773.TripleRigidity

/-! A plane containing eight first factors cannot carry a common
right kernel on the corresponding second factors. -/
namespace MatrixAlgebras.R017773.Simultaneous
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal MatrixAlgebras.R017773.Ninth MatrixAlgebras.R017773.CircuitGroup
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {l x : Vec 3 K} {G : Support r}

theorem seven (size : r ≤ 21) (hl : l ≠ 0) (hx : x ≠ 0)
    (sub : G ⊆ labels d l) (right : ∀ i ∈ G, V d i *ᵥ x = 0) :
    G.card ≤ 7 := by
  by_contra! many
  have bound := Sections.eight size d l hl
  have eq : labels d l = G := (eq_of_subset_of_card_le sub (by omega)).symm
  subst G
  have budget : Budget d l := by
    obtain ⟨I,n,hI⟩ := Sections.two size d l hl
    exact ⟨I,by rw [outside,card_compl,Fintype.card_fin]; omega,hI⟩
  have miss (C) (hc : Supported d (labels d l) C) : C *ᵥ x = 0 := by
    funext a
    have eq := Internal.pair hc (Pi.single a 1) (Pi.single 0 1)
      (vecMulVec x (Pi.single 0 1))
    rw [sum_eq_zero,outer_mulVec,single_dotProduct] at eq
    · simpa [single_dotProduct] using eq.symm
    · intro i hi
      rw [eval_row,← dotProduct_mulVec,right i hi,dotProduct_zero,mul_zero,zero_mul]
  obtain ⟨E⟩ := evaluations d hl
  obtain ⟨_,_,_,_,_,_,hM,hN,pm,pn,qm,qn⟩ := two_circuits budget E hl hx miss
  exact simultaneous_impossible hl budget hM hN right pm pn qm qn

end
end MatrixAlgebras.R017773.Simultaneous

