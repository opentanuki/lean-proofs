import Catalogue.MonomialAlgebrasRadicalCubeZero
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Transform
import OpenTanuki.Bilinear.Quantities

/-! Multiplication in the nonunital monomial algebra with radical cube zero on `r` letters whose
words are all `r²` words of length two. Two letters `x_i, x_j` multiply to the word `x_i x_j`, and
every other product of basis elements vanishes, so the product is the sum of the `r²` products of
letter coordinates, and the words are `r²` independent values. -/

namespace MonomialAlgebrasRadicalCubeZero.R004505
open OpenTanuki Catalogue MonomialAlgebrasRadicalCubeZero HopfQuiverLocal

/-- All `r²` words of length two. -/
abbrev Sr (r : ℕ) : Fin (r * r) ↪ Fin r × Fin r := finProdFinEquiv.symm.toEmbedding

/-- The numbering of the basis. -/
abbrev er (r : ℕ) := indexEquiv r (r * r) false

/-- The dimension `r + r²`. -/
abbrev Nr (r : ℕ) : ℕ := (if false = true then 1 else 0) + r + r * r

/-- The structure tensor. -/
noncomputable abbrev Tr (r : ℕ) := MonomialAlgebrasRadicalCubeZero.tensor r (r * r) (Sr r) false ℂ

theorem Tr_apply (r : ℕ) (p q s : Index r (r * r) false) :
    Tr r ((er r).symm p) ((er r).symm q) ((er r).symm s) =
      if IsProduct (Sr r) p q s then 1 else 0 := by
  simp only [Tr, MonomialAlgebrasRadicalCubeZero.tensor, numbered, relTensor, Equiv.apply_symm_apply]

/-- The decomposition with one term for each word. -/
noncomputable def dec (r : ℕ) : Decomposition (Tr r) (r * r) where
  a := fun t a => if er r a = Sum.inl (Sum.inr (Sr r t).1) then 1 else 0
  b := fun t b => if er r b = Sum.inl (Sum.inr (Sr r t).2) then 1 else 0
  c := fun t c => if er r c = Sum.inr t then 1 else 0
  coefficients := fun a b c => by
    obtain ⟨p, rfl⟩ := (er r).symm.surjective a
    obtain ⟨q, rfl⟩ := (er r).symm.surjective b
    obtain ⟨s, rfl⟩ := (er r).symm.surjective c
    rw [Tr_apply]
    simp only [Equiv.apply_symm_apply]
    rcases p with (z | i) | w
    · exact absurd z.isLt (by simp)
    · rcases q with (z | j) | w'
      · exact absurd z.isLt (by simp)
      · rcases s with (z | k) | w''
        · exact absurd z.isLt (by simp)
        · simp [IsProduct]
        · simp only [IsProduct, Sum.inl.injEq, Sum.inr.injEq, ite_mul, one_mul, zero_mul,
            Prod.ext_iff]
          rw [Finset.sum_eq_single w'' (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
          split_ifs <;> simp_all
      · simp [IsProduct]
    · simp [IsProduct]

theorem upper (r : ℕ) : tensorRank (Tr r) ≤ r * r := tensorRank_le (dec r)

theorem lower (r : ℕ) : r * r ≤ borderRank (Tr r) := by
  let S' : Matrix (Fin (r * r)) (Fin (Nr r)) ℂ :=
    fun o' o => if er r o = Sum.inr o' then 1 else 0
  have h1 : borderRank ((Tr r).transform (1 : Matrix (Fin (Nr r)) (Fin (Nr r)) ℂ)
      (1 : Matrix (Fin (Nr r)) (Fin (Nr r)) ℂ) S') ≤ borderRank (Tr r) :=
    borderRank_transform_le _ _ _ _
  refine le_trans ?_ h1
  refine le_borderRank_of_selection_third _ (fun o' => ((er r).symm (Sum.inl (Sum.inr (Sr r o').1)),
    (er r).symm (Sum.inl (Sum.inr (Sr r o').2)))) fun o o' => ?_
  rw [Tensor.transform_apply]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [← Equiv.sum_comp (er r).symm]
  simp only [S', Equiv.apply_symm_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Tr_apply, IsProduct]
  simp only [Sr, Equiv.toEmbedding_apply]
  have hinj : ∀ o o' : Fin (r * r), o.divNat = o'.divNat → o.modNat = o'.modNat → o = o' := by
    intro o o' h1 h2
    apply finProdFinEquiv.symm.injective
    rw [finProdFinEquiv_symm_apply, finProdFinEquiv_symm_apply, h1, h2]
  by_cases h : o = o'
  · subst h
    simp
  · have h3 : ¬(o.divNat = o'.divNat ∧ o.modNat = o'.modNat) := fun h2 => h (hinj _ _ h2.1 h2.2)
    simp_all

theorem main (r : ℕ) :
    OpenTanuki.bilinearRank (Catalogue.monomialRadicalCubeZeroMultiplication r (r * r) finProdFinEquiv.symm.toEmbedding false ℂ) = (r ^ 2) := by
  show algebraRank ℂ (MonomialAlgebrasRadicalCubeZero r (r * r) (Sr r) false ℂ) = r ^ 2
  rw [Phase1.algebraRank_structAlg, sq]
  exact le_antisymm (upper r) ((lower r).trans (borderRank_le_tensorRank _))

end MonomialAlgebrasRadicalCubeZero.R004505