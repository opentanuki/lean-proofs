import MatrixAlgebras.R017773.RectPhysical
import MatrixAlgebras.R017773.RectCut

/-! The 2×2×3 lower bound over an infinite field. -/
namespace MatrixAlgebras.R017773.Rect
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Few

theorem eleven (K : Type*) [Field K] [Infinite K] : RectCut.Eleven K := by
  intro ι _ U β γ eval
  let P : Model K ι (Lift K) 2 := {
    U := U
    β := β
    γ := γ
    test := LinearMap.id
    inj := Function.injective_id
    full := by
      intro B h
      ext e b
      let C := vecMulVec (Pi.single 0 (1 : K) : Vec 2 K) (Pi.single e (1 : K))
      have hz := h C (Pi.single b 1)
      change C *ᵥ (B *ᵥ Pi.single b 1) = 0 at hz
      unfold C at hz
      rw [outer,single_dotProduct,one_mul] at hz
      simpa using congrFun hz 0
    eval := by
      intro a z B C
      simpa only [single_dotProduct,one_mul,LinearMap.id_apply] using
        eval (Pi.single a 1) z B C }
  obtain ⟨Q⟩ := P.projection
  have h := Q.first_bound
  have l := Q.de
  have e := Q.floor_two
  have f := Q.ceiling
  have b := card_le_univ P.active
  have dim : Module.finrank K (Lift K) = 6 := by simp [Lift,Module.finrank_matrix]
  omega

end MatrixAlgebras.R017773.Rect
