import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.NullFiliformZinbielAlgebras

/-! Over every field of characteristic zero, the commutator `(x, y) ↦ x y - y x` of the
null-filiform Zinbiel algebra `Z^d_1` with `d ≥ 3` has tensor rank at least `d - 1`. The commutators
`[e_1, e_2] = -e_3` and `[e_i, e_1] = (i - 1) e_(i+1)` for `2 ≤ i ≤ d - 1` give a diagonal submatrix
of the first flattening, whose entries are nonzero in characteristic zero. -/

namespace NullFiliformZinbielAlgebras.R007099

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` of characteristic zero, the commutator of `Z^d_1` with `d ≥ 3` has tensor
rank at least `d - 1`: the commutators with `e_1, …, e_(d-1)` are linearly independent. -/
theorem main (d : ℕ) (hd : 3 ≤ d) (F : Type*) [Field F] [CharZero F] :
    d - 1 ≤ bilinearRank (nullFiliformZinbielCommutator d F) := by
  have h := le_tensorRank_of_triangular_first
    (fun a b c => NullFiliformZinbielAlgebras.tensor d F a b c -
      NullFiliformZinbielAlgebras.tensor d F b a c)
    (fun a : Fin (d - 1) => (⟨a, by omega⟩ : Fin d))
    (fun a => (⟨1 - a, by omega⟩, ⟨a + 1 + (1 - a), by have := a.isLt; omega⟩))
    (fun a b hab => by
      have ha := a.isLt
      have hb := b.isLt
      have hab' : (b : ℕ) < a := hab
      simp only [NullFiliformZinbielAlgebras.tensor]
      split_ifs <;> first | omega | simp)
    (fun a => by
      have ha := a.isLt
      by_cases ha0 : (a : ℕ) = 0
      · simp only [NullFiliformZinbielAlgebras.tensor, ↓reduceIte, ha0]
        norm_num
      · have e0 : 1 - (a : ℕ) = 0 := by omega
        have e1 : (a : ℕ) + 1 + 1 = (a : ℕ) + 1 + (0 + 1) := by omega
        have e2 : (a : ℕ) + 1 + 1 = 0 + 1 + ((a : ℕ) + 1) := by omega
        simp only [NullFiliformZinbielAlgebras.tensor, e0, ← e1, ← e2, ↓reduceIte]
        have e3 : (a : ℕ) + 1 + 1 - 1 = (a : ℕ) + 1 := by omega
        rw [e3, zero_add, Nat.choose_one_right, Nat.choose_self, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right]
        exact_mod_cast ha0)
  exact h.trans_eq (bilinearRank_structAlg_commutator (NullFiliformZinbielAlgebras.tensor d F)).symm

end NullFiliformZinbielAlgebras.R007099
