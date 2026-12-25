import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.NullFiliformZinbielAlgebras

/-! Over every field, multiplication in the null-filiform Zinbiel algebra `Z^d_1` has tensor rank at
least `d - 1`. The products `e_1 e_j = binom(j, j) e_(j+1) = e_(j+1)` show that right multiplication
by `e_1, …, e_(d-1)` gives linearly independent maps: the second flattening has a diagonal submatrix
with entries `1`. -/

namespace NullFiliformZinbielAlgebras.R007088

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in `Z^d_1` has tensor rank at least `d - 1`: the products
`e_1 e_j = e_(j+1)` make the right multiplications by `e_1, …, e_(d-1)` linearly independent. -/
theorem main (d : ℕ) (F : Type*) [Field F] :
    d - 1 ≤ bilinearRank (nullFiliformZinbielMultiplication d F) := by
  have h := le_tensorRank_of_triangular_second (NullFiliformZinbielAlgebras.tensor d F)
    (fun a : Fin (d - 1) => (⟨a, by have := a.isLt; omega⟩ : Fin d))
    (fun a => ((⟨a + 1, by have := a.isLt; omega⟩ : Fin d), (⟨0, by have := a.isLt; omega⟩ : Fin d)))
    (fun a b hab => by
      have hab' : (b : ℕ) < a := hab
      simp only [NullFiliformZinbielAlgebras.tensor]
      split_ifs <;> first | rfl | omega)
    (fun a => by
      simp only [NullFiliformZinbielAlgebras.tensor]
      have e : 0 + 1 + ((a : ℕ) + 1) - 1 = (a : ℕ) + 1 := by omega
      split_ifs <;> first | (rw [e, Nat.choose_self, Nat.cast_one]; exact one_ne_zero) | omega)
  exact h.trans_eq (algebraRank_structAlg (NullFiliformZinbielAlgebras.tensor d F)).symm

end NullFiliformZinbielAlgebras.R007088
