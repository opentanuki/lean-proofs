import Catalogue.ElementaryAbelian2GroupAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Tensor.Kronecker
import OpenTanuki.Tensor.KroneckerTransform
import OpenTanuki.Algebra.Structure
import OpenTanuki.Catalogue.Dyadic

/-! Over every field in which `2 ≠ 0`, the dyadic convolution of length `2^n`, the multiplication of
`R[C_2^n]`, has border rank `2^n`. For `n = 1` the two products `(x_0 + x_1)(y_0 + y_1)` and
`(x_0 - x_1)(y_0 - y_1)`, halved, give `x_0 y_0 + x_1 y_1` and `x_0 y_1 + x_1 y_0`. Writing an index
of length `2^(n+1)` as `2 a + b` with `b < 2`, the exclusive or acts separately on `a` and `b`, so
the tensor of length `2^(n+1)` is a relabelling of the Kronecker product of the tensors of lengths
`2^n` and `2`, and the rank is at most `2^n · 2`. The first flattening has an identity submatrix of
size `2^n`, which gives the matching lower bound. -/

namespace ElementaryAbelianTwoGroupAlgebras.R021930
open OpenTanuki Catalogue

/-- Appending the bits `a, b < 2` to `u, v` commutes with the bitwise exclusive or. -/
theorem xor_add_two_mul (a b u v : ℕ) (ha : a < 2) (hb : b < 2) :
    (a + 2 * u) ^^^ (b + 2 * v) = (a ^^^ b) + 2 * (u ^^^ v) := by
  have key := Nat.xor_bit (decide (a = 1)) u (decide (b = 1)) v
  simp only [Nat.bit_val] at key
  rw [add_comm a, add_comm b, add_comm (a ^^^ b)]
  interval_cases a <;> interval_cases b <;> simpa using key

/-- The relabelling of an index of length `2^(n+1)` as a pair. -/
def split (n : ℕ) : Fin (2 ^ (n + 1)) → Fin (2 ^ n * 2 ^ 1) := Fin.cast (by ring)

theorem dyadic_succ (R : Type) [CommRing R] (n : ℕ) :
    (Tensor.dyadicConvolution (n + 1) : Tensor _ _ _ R) =
      (Tensor.kron (Tensor.dyadicConvolution n : Tensor _ _ _ R) (Tensor.dyadicConvolution 1)).reindex
        (split n) (split n) (split n) := by
  funext i j o
  simp only [Tensor.reindex, Tensor.kron, Tensor.dyadicConvolution, split, finProdFinEquiv_symm_apply,
    Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, pow_one]
  have hi : (i : ℕ) = (i : ℕ) % 2 + 2 * ((i : ℕ) / 2) := (Nat.mod_add_div _ _).symm
  have hj : (j : ℕ) = (j : ℕ) % 2 + 2 * ((j : ℕ) / 2) := (Nat.mod_add_div _ _).symm
  have ho : (o : ℕ) = (o : ℕ) % 2 + 2 * ((o : ℕ) / 2) := (Nat.mod_add_div _ _).symm
  have hx := xor_add_two_mul ((i : ℕ) % 2) ((j : ℕ) % 2) ((i : ℕ) / 2) ((j : ℕ) / 2)
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  rw [← hi, ← hj] at hx
  have hlt : (i : ℕ) % 2 ^^^ (j : ℕ) % 2 < 2 := by
    have h1 := Nat.mod_lt (i : ℕ) (show 2 > 0 by norm_num)
    have h2 := Nat.mod_lt (j : ℕ) (show 2 > 0 by norm_num)
    interval_cases ((i : ℕ) % 2) <;> interval_cases ((j : ℕ) % 2) <;> decide
  have ho2 := Nat.mod_lt (o : ℕ) (show 2 > 0 by norm_num)
  rw [hx]
  by_cases h1 : (i : ℕ) / 2 ^^^ (j : ℕ) / 2 = (o : ℕ) / 2 <;>
    by_cases h2 : (i : ℕ) % 2 ^^^ (j : ℕ) % 2 = (o : ℕ) % 2 <;> simp only [h1, h2, ↓reduceIte]
  · rw [ite_eq_left (by omega)]; simp
  · rw [ite_eq_right (by omega)]; simp
  · rw [ite_eq_right (by omega)]; simp
  · rw [ite_eq_right (by omega)]; simp

theorem rank_one (R : Type) [CommRing R] [Invertible (2 : R)] :
    tensorRank (Tensor.dyadicConvolution 1 : Tensor _ _ _ R) ≤ 2 :=
  tensorRank_le
    { a := ![![1, 1], ![1, -1]]
      b := ![![1, 1], ![1, -1]]
      c := ![![⅟2, ⅟2], ![⅟2, -⅟2]]
      coefficients := by
        intro i j o
        fin_cases i <;> fin_cases j <;> fin_cases o <;>
          simp [Tensor.dyadicConvolution, Fin.sum_univ_two] }

theorem rank_le (R : Type) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    tensorRank (Tensor.dyadicConvolution n : Tensor _ _ _ R) ≤ 2 ^ n := by
  induction n with
  | zero =>
    have h : (Tensor.dyadicConvolution 0 : Tensor _ _ _ R) = Tensor.unit 1 := by
      funext i j o
      fin_cases i; fin_cases j; fin_cases o
      simp [Tensor.dyadicConvolution, Tensor.unit]
    rw [h]
    exact tensorRank_unit_le 1
  | succ n ih =>
    rw [dyadic_succ]
    refine (tensorRank_reindex_le _ _ _ _).trans ((tensorRank_kron_le _ _).trans ?_)
    exact (Nat.mul_le_mul ih (rank_one R)).trans_eq (pow_succ 2 n).symm

theorem main (n : ℕ) (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.bilinearBorderRank (Catalogue.dyadicConvolution n R) = (2 ^ n) := by
  have : Invertible (2 : R) := invertibleOfNonzero hchar2
  rw [show OpenTanuki.bilinearBorderRank (Catalogue.dyadicConvolution n R) =
      OpenTanuki.bilinearBorderRank (LinearMap.mul R (ElementaryAbelian2GroupAlgebras n R)) from rfl,
    bilinearBorderRank_mul_eq (ElementaryAbelian2GroupAlgebras.basis n R),
    ElementaryAbelian2GroupAlgebras.structureTensor_basis]
  exact le_antisymm ((borderRank_le_tensorRank _).trans (rank_le R n))
    (le_borderRank_dyadicConvolution n)

end ElementaryAbelianTwoGroupAlgebras.R021930