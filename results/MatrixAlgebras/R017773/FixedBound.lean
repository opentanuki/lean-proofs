import MatrixAlgebras.R017773.FixedSets
namespace MatrixAlgebras.R017773.FixedCase
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.OneWord MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Vec 3 ℂ} {i j : Fin 21}


namespace Frame
variable {P : Setup d v} (R : Frame P)


def block (j k : Fin 3) :
    (↥R.read.ker × ↥(E d v) × ↥(E d v)) →ₗ[ℂ] Triple ℂ where
  toFun f b := R.k b • f.1.val + (Pi.single j (1 : ℂ) : Col) b • f.2.1.val +
    (Pi.single k (1 : ℂ) : Col) b • f.2.2.val
  map_add' f g := by
    funext b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,smul_add]
    abel
  map_smul' t f := by
    funext b
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,smul_add,
      RingHom.id_apply]
    rw [smul_comm (R.k b),smul_comm ((Pi.single j (1 : ℂ) : Col) b),
      smul_comm ((Pi.single k (1 : ℂ) : Col) b)]

lemma block_mem (j k : Fin 3) (f) : R.block j k f ∈ H d v (I d v) :=
  (H d v (I d v)).add_mem ((H d v (I d v)).add_mem (R.projection f.1)
    (covered P f.2.1.property (Pi.single j 1))) (covered P f.2.2.property (Pi.single k 1))

include R in
theorem impossible : False := by
  obtain ⟨i,hi⟩ := nonzero_coord R.nk
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let M := (R.block j k).codRestrict (H d v (I d v)) (R.block_mem j k)
  have inj : Function.Injective M := by
    intro x y h
    have zero : R.block j k (x - y) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val h
    apply sub_eq_zero.mp
    generalize x - y = f at *
    have h₁ : f.1.val = 0 := by
      simpa [block,Pi.single_apply,hij,hik,hi] using congrFun zero i
    have h₂ : f.2.1.val = 0 := by
      simpa [block,Pi.single_apply,h₁,hjk] using congrFun zero j
    have h₃ : f.2.2.val = 0 := by
      simpa [block,Pi.single_apply,h₁,hjk.symm] using congrFun zero k
    exact Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))
  have bound := (LinearMap.finrank_le_finrank_of_injective inj).trans (Physical.rank d v (I d v))
  rw [Module.finrank_prod,Module.finrank_prod,P.F.he] at bound
  have := small P
  have := R.seven
  omega

end Frame
end
end MatrixAlgebras.R017773.FixedCase

