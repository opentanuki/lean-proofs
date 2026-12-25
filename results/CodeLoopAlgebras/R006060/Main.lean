import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.CodeLoopAlgebras
import Catalogue.RankHelpers.CodeLoops
/-! Over every nonzero commutative ring, the right division `[a] / [b] := [a / b]` of the code loop
algebra, for the code loop of a doubly even code `C` with `2^k` words, numbered by `e`, has tensor
rank at most `4^(k+1)`. One product suffices for each of the `4^(k+1)` pairs of basis elements. -/

namespace CodeLoopAlgebras.R006060

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the right division `[a] / [b] := [a / b]` of the code loop algebra has tensor rank
at most `4^(k+1)`. -/
theorem main {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : Structures.IsDoublyEven C) (f :
    Structures.CodeFactorSet C) {k : ℕ} (e : C ≃ Fin (2 ^ k)) (R : Type*) [CommRing R]
    [StrongRankCondition R] :
    bilinearRank (codeLoopAlgebraRightDivision hC f R) ≤ 4 ^ (k + 1) := by
  have h := bilinearRank_le_finrank_mul_finrank (codeLoopAlgebraRightDivision hC f R)
  rw [finrank_eq_of_basis (CodeLoopAlgebras.basis hC f R e)] at h
  exact h.trans_eq (by rw [← mul_pow]; norm_num)

end CodeLoopAlgebras.R006060
