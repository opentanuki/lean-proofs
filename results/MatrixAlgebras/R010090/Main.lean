import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.KroneckerProduct

/-! Over every field, the Kronecker product of an `m × n` matrix and a `p × q` matrix has tensor
rank at least `mnpq`. Each output entry is a single product `x_{ij} y_{kl}`, so the products of
basis matrices are the output basis vectors and the values span the output. -/

namespace MatrixAlgebras.R010090

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the Kronecker product of an `m × n` and a `p × q` matrix over `F` has
tensor rank at least `m * n * p * q`. -/
theorem main (m n p q : ℕ) (F : Type*) [Field F] :
    m * n * p * q ≤ bilinearRank (kroneckerProduct F m n p q) := by
  have h := card_le_bilinearRank_of_triangular_values (Pi.basisFun F (Fin (m * p * (n * q))))
    (kroneckerProduct F m n p q)
    (fun o => Pi.single (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm o).1).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1)) 1)
    (fun o => Pi.single (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm o).1).2,
      (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2)) 1) (fun _ => 0) (fun o => ?_)
    (fun o o' hne hz => ?_)
  · simp only [Fintype.card_fin] at h
    exact h.trans_eq' (by ring)
  · obtain ⟨⟨ik, jl⟩, rfl⟩ := finProdFinEquiv.surjective o
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective ik
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective jl
    simp [kroneckerProduct_apply]
  · exfalso
    obtain ⟨⟨ik, jl⟩, rfl⟩ := finProdFinEquiv.surjective o
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective ik
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective jl
    obtain ⟨⟨ik', jl'⟩, rfl⟩ := finProdFinEquiv.surjective o'
    obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective ik'
    obtain ⟨⟨j', l'⟩, rfl⟩ := finProdFinEquiv.surjective jl'
    simp only [Pi.basisFun_repr, kroneckerProduct_apply, Equiv.symm_apply_apply] at hz
    simp [Pi.single_apply] at hz
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
    exact hne rfl

end MatrixAlgebras.R010090
