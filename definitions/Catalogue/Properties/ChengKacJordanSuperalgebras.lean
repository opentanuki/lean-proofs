import Catalogue.ChengKacJordanSuperalgebras
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Cheng-Kac Jordan superalgebras `JCK(Z, δ)` over `Z = F[t]/(t^p)` that the
record O000239 asserts: `JCK(Z, δ)` is unital (`isUnital`), with identity `1`, the identity of the
even Jordan algebra over `Z`, which also satisfies `1 · gx = gx` and `1 · g x_j = g x_j`. The proof
uses only `p ≥ 1`, so it covers every odd prime `p` and every field `F`, of any characteristic. -/

namespace Catalogue.ChengKacJordanSuperalgebras

open Properties

/-- For every `p ≥ 1`, in particular every odd prime `p`, and every field `F`, the Cheng-Kac Jordan
superalgebra `JCK(Z, δ)` over `Z = F[t]/(t^p)` is unital, with identity `1`. -/
theorem isUnital {p : ℕ} (hp : 0 < p) (F : Type*) [Field F] :
    Properties.IsUnital (ChengKacJordanSuperalgebras p F) := by
  have h0 : (⟨0, by omega⟩ : Fin (8 * p)) = finProdFinEquiv (0, ⟨0, hp⟩) :=
    Fin.ext (by simp [finProdFinEquiv])
  refine StructAlg.isUnital_of_tensor ⟨0, by omega⟩ (fun j k => ?_) (fun j k => ?_)
  all_goals
    obtain ⟨⟨s, a⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨t, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [h0]
    simp only [tensor, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    fin_cases s <;> fin_cases t <;> simp [coeff, truncMulCoeff, Fin.val_inj, eq_comm]

end Catalogue.ChengKacJordanSuperalgebras
